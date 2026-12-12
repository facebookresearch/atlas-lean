/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Matrix.Block
public import MathlibExt.LinearAlgebra.Matrix.JordanBlock
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Dynamics.Newton
import Mathlib.RingTheory.Adjoin.Singleton
import Mathlib.Data.Fintype.EquivFin
import MathlibExt.LinearAlgebra.Matrix.JordanNormalForm

/-!
# Square roots of invertible split operators over the original field

At a nonsquare eigenvalue, every shifted-power kernel has even dimension: restricting a
putative square root to that kernel makes the determinant of the original restriction a square.
Successive nullities then imply even multiplicity at each individual block size. Conversely,
equal blocks can be paired to admit a square root regardless of their label. At a square label,
a Newton lift on a single block suffices when two is invertible in the field.
-/

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- If `T` is a square, every finite-level generalized eigenspace of `T` at a
nonsquare scalar has even dimension. -/
private theorem even_finrank_ker_pow_sub_smul_of_sq_eq {S T : End K V} {u : K}
    (hST : S ^ 2 = T) (hu : ¬ ∃ z : K, z ^ 2 = u) (k : ℕ) :
    Even (finrank K (LinearMap.ker ((T - u • 1) ^ k))) := by
  classical
  rw [← genEigenspace_nat]
  let U := T.genEigenspace u k
  change Even (finrank K U)
  have hcomm : Commute T S := hST ▸ (Commute.refl S).pow_left 2
  let A : End K U := T.restrict (mapsTo_genEigenspace_of_comm (Commute.refl T) u k)
  let B : End K U := S.restrict (mapsTo_genEigenspace_of_comm hcomm u k)
  have hBA : B ^ 2 = A := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact LinearMap.congr_fun hST (x : V)
  have hnil : IsNilpotent (A - u • 1) := by
    convert isNilpotent_restrict_genEigenspace_nat T u k using 1
    exact LinearMap.ext fun _ ↦ Subtype.ext rfl
  -- Evaluate the characteristic polynomial of the nilpotent `u • 1 - A` at `u`.
  have hneg : IsNilpotent (u • 1 - A) := by simpa only [neg_sub] using hnil.neg
  have hdet : B.det ^ 2 = u ^ finrank K U := by
    have he := congrArg (Polynomial.eval u) hneg.charpoly_eq_X_pow_finrank
    rw [LinearMap.eval_charpoly, Algebra.algebraMap_eq_smul_one, sub_sub_cancel,
      Polynomial.eval_pow, Polynomial.eval_X] at he
    simpa only [← hBA, map_pow] using he
  -- In odd dimension `2*m+1`, dividing `det B` by `u^m` gives a square root of `u`.
  by_contra hn
  obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hn
  have hu0 : u ≠ 0 := fun h ↦ hu ⟨0, by simp [h]⟩
  apply hu
  refine ⟨B.det / u ^ m, ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hu0)), hdet, hm,
    pow_succ, mul_comm 2 m, pow_mul, mul_comm]

end Module.End

open scoped BigOperators

/-- If all the truncated size sums for a label are even, then each positive size
occurs an even number of times with that label. Positivity rules out size zero. -/
private theorem even_card_label_size_of_even_sum_min {I K : Type*} [Fintype I] [DecidableEq K]
    (s : I → ℕ) (hs : ∀ i, 0 < s i) (a : I → K) (u : K)
    (h : ∀ r : ℕ, Even (∑ i, if a i = u then min r (s i) else 0)) :
    ∀ r : ℕ, Even (Fintype.card {i : I // a i = u ∧ s i = r}) := by
  let total (r : ℕ) := ∑ i, if a i = u then min r (s i) else 0
  let above (r : ℕ) := ∑ i, if a i = u ∧ r < s i then 1 else 0
  have step (r : ℕ) : total (r + 1) = total r + above r := by
    unfold total above
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases ha : a i = u <;> simp [ha]
    split_ifs <;> omega
  have evenAbove (r : ℕ) : Even (above r) := by
    have h₀ : total r % 2 = 0 := Nat.even_iff.mp (h r)
    have h₁ : total (r + 1) % 2 = 0 := Nat.even_iff.mp (h (r + 1))
    rw [step] at h₁
    exact Nat.even_iff.mpr (by omega)
  intro r
  cases r with
  | zero =>
    have hz (i : I) : s i ≠ 0 := Nat.ne_of_gt (hs i)
    simp [hz]
  | succ r =>
    have splitCount : above r = above (r + 1) +
        Fintype.card {i : I // a i = u ∧ s i = r + 1} := by
      unfold above
      rw [Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases ha : a i = u <;> simp [ha]
      split_ifs <;> omega
    have h₀ := Nat.even_iff.mp (evenAbove r)
    have h₁ := Nat.even_iff.mp (evenAbove (r + 1))
    rw [splitCount] at h₀
    exact Nat.even_iff.mpr (by omega)

namespace MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

open LinearMap Module


variable {K : Type*} [Field K]

private theorem jordanBlock_shift (s : ℕ) (a u : K) :
    (jordanBlock s a).mulVecLin - u • 1 = (jordanBlock s (a - u)).mulVecLin := by
  have h : jordanBlock s a - u • (1 : Matrix (Fin s) (Fin s) K) = jordanBlock s (a - u) := by
    ext i j
    by_cases e : i = j
    · subst j
      simp [jordanBlock_apply]
    · simp [jordanBlock_apply, e]
  change Matrix.toLin' _ - u • 1 = Matrix.toLin' _
  rw [← h, map_sub, map_smul, Matrix.toLin'_one]
  rfl

private theorem jordanBlock_zero_apply (s : ℕ) (x : Fin s → K) (i : Fin s) :
    (jordanBlock s (0 : K)).mulVecLin x i =
      if h : i.val + 1 < s then x ⟨i.val + 1, h⟩ else 0 := by
  change (∑ j : Fin s, jordanBlock s 0 i j * x j) = _
  simp only [jordanBlock_apply, ite_self, ite_mul, one_mul, zero_mul]
  split_ifs with hi
  · let k : Fin s := ⟨i.val + 1, hi⟩
    have hk (j : Fin s) : (i.val + 1 = j.val) ↔ k = j := (@Fin.ext_iff s k j).symm
    simp [hk, k]
  · apply Finset.sum_eq_zero
    intro j _
    simp [show i.val + 1 ≠ j.val by have := j.isLt; omega]

private theorem jordanBlock_zero_pow_apply (s r : ℕ) (x : Fin s → K) (i : Fin s) :
    ((jordanBlock s (0 : K)).mulVecLin ^ r) x i =
      if h : i.val + r < s then x ⟨i.val + r, h⟩ else 0 := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, jordanBlock_zero_apply]
    by_cases h : i.val + 1 < s
    · rw [dite_eq_left h, ih]
      simp only [Nat.add_assoc, Nat.add_comm 1 r]
    · rw [dite_eq_right h, dite_eq_right (show ¬ i.val + (r + 1) < s by omega)]

private theorem mem_ker_jordanBlock_zero_pow_iff (s r : ℕ) (x : Fin s → K) :
    x ∈ ker ((jordanBlock s (0 : K)).mulVecLin ^ r) ↔ ∀ j : Fin s, r ≤ j.val → x j = 0 := by
  rw [mem_ker, funext_iff]
  simp only [jordanBlock_zero_pow_apply, Pi.zero_apply]
  constructor
  · intro h j hj
    let i : Fin s := ⟨j.val - r, by have := j.isLt; omega⟩
    have e : i.val + r = j.val := Nat.sub_add_cancel hj
    simpa [e, j.isLt] using h i
  · intro h i
    split_ifs with hi
    · exact h _ (by dsimp; omega)
    · rfl

private theorem finrank_ker_jordanBlock_zero_pow (s r : ℕ) :
    finrank K (ker ((jordanBlock s (0 : K)).mulVecLin ^ r)) = min r s := by
  -- Restriction to the first `min r s` coordinates has inverse extension by zero.
  let e : ker ((jordanBlock s (0 : K)).mulVecLin ^ r) ≃ₗ[K] (Fin (min r s) → K) :=
    { toFun := fun x i ↦ x.val ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩
      invFun := fun y ↦ ⟨fun j ↦ if h : j.val < min r s then y ⟨j.val, h⟩ else 0, by
        apply (mem_ker_jordanBlock_zero_pow_iff ..).2
        intro j hj
        simp [show ¬ j.val < min r s by omega]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext j
        dsimp only
        split_ifs with h
        · rfl
        · have hj : r ≤ j.val := by have := j.isLt; omega
          exact ((mem_ker_jordanBlock_zero_pow_iff ..).1 x.property j hj).symm
      right_inv := by intro y; funext i; simp [i.isLt]
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  simpa [finrank_pi] using e.finrank_eq

private theorem jordanBlock_injective (s : ℕ) {a : K} (ha : a ≠ 0) :
    Function.Injective (jordanBlock s a).mulVecLin := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  have hu : (jordanBlock s a).IsUpperTriangular := by
    intro i j h
    have hj : j.val < i.val := h
    simp [jordanBlock_apply, show i.val + 1 ≠ j.val by omega, show i ≠ j by exact ne_of_gt h]
  rw [Matrix.det_of_isUpperTriangular hu]
  simp [jordanBlock_apply, ha]

/-- A shifted Jordan block contributes its truncated size at its eigenvalue, and zero elsewhere. -/
private theorem finrank_ker_jordanBlock_sub_smul_pow [DecidableEq K] (s : ℕ) (a u : K) (r : ℕ) :
    finrank K (ker (((jordanBlock s a).mulVecLin - u • 1) ^ r)) =
      if a = u then min r s else 0 := by
  rw [jordanBlock_shift]
  split_ifs with h
  · subst a
    rw [sub_self, finrank_ker_jordanBlock_zero_pow]
  · have hinj := jordanBlock_injective s (sub_ne_zero.mpr h)
    have hp : Function.Injective ((jordanBlock s (a - u)).mulVecLin ^ r) := by
      rw [FunLike.coe_pow_eq_iterate]
      exact hinj.iterate _
    rw [ker_eq_bot.mpr hp, finrank_bot]

/-- On a product of Jordan blocks, the nullity is the sum of the truncated sizes of precisely
those blocks whose diagonal entry is `u`. No positivity of `n` or `r` is required. -/
private theorem finrank_ker_piMap_jordanBlock_sub_smul_pow [DecidableEq K] {n : ℕ}
    (d : Fin n → ℕ) (a : Fin n → K) (u : K) (r : ℕ) :
    finrank K (ker ((LinearMap.piMap (fun i ↦ (jordanBlock (d i + 1) (a i)).mulVecLin) -
      u • 1) ^ r)) = ∑ i, if a i = u then min r (d i + 1) else 0 := by
  let B (i : Fin n) := (jordanBlock (d i + 1) (a i)).mulVecLin
  let T := LinearMap.piMap B - u • 1
  let F (i : Fin n) := B i - u • 1
  have coord (k : ℕ) (x : (i : Fin n) → Fin (d i + 1) → K) (i : Fin n) :
      (T ^ k) x i = (F i ^ k) (x i) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, ih, pow_succ, mul_apply_eq_comp]
      rfl
  let e : ker (T ^ r) ≃ₗ[K] ((i : Fin n) → ker (F i ^ r)) :=
    { toFun := fun x i ↦ ⟨x.val i, (coord r x.val i).symm.trans (congrFun x.property i)⟩
      invFun := fun y ↦ ⟨fun i ↦ (y i).val, funext fun i ↦ (coord r _ i).trans (y i).property⟩
      left_inv := by intro x; rfl
      right_inv := by intro y; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  change finrank K (ker (T ^ r)) = _
  rw [e.finrank_eq, finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ finrank_ker_jordanBlock_sub_smul_pow _ _ _ _

end MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

open Polynomial Module

namespace MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

/-- A single Jordan block with nonzero square eigenvalue has a square root in
characteristic different from two. -/
private theorem exists_sq_eq_jordanBlock_mulVecLin {K : Type*} [Field K] [NeZero (2 : K)]
    (d : ℕ) (c : K) (hc : c ≠ 0) :
    ∃ R : End K (Fin (d + 1) → K), R ^ 2 = (jordanBlock (d + 1) (c ^ 2)).mulVecLin := by
  classical
  let J := jordanBlock (d + 1) (c ^ 2)
  have ht : J.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    have hlt : j.val < i.val := hij
    simp [J, jordanBlock, show i.val + 1 ≠ j.val by omega, ne_of_gt hij]
  have hχ : J.charpoly = (X - C (c ^ 2)) ^ (d + 1) := by
    rw [J.charpoly_of_isUpperTriangular ht]
    simp [J, jordanBlock]
  -- Work inside the commutative algebra generated by this block, rather than
  -- the full (usually noncommutative) matrix algebra.
  let A := Algebra.adjoin K {J}
  let t : A := ⟨J, Algebra.self_mem_adjoin_singleton K J⟩
  let x := algebraMap K A c
  have hnil : IsNilpotent (t - x ^ 2) := by
    use d + 1
    apply Subtype.ext
    have h := J.aeval_self_charpoly
    rw [hχ, map_pow, map_sub, aeval_X, aeval_C] at h
    simpa [t, x, ← map_pow] using h
  -- For P(Y) = Y² - t, the residual at x is nilpotent and P'(x) = 2c is a unit.
  let P : A[X] := X ^ 2 - C t
  have hP : IsNilpotent (aeval x P) := by
    simpa [P] using hnil.neg
  have hP' : IsUnit (aeval x (derivative P)) := by
    have hder : aeval x (derivative P) = algebraMap K A (2 * c) := by
      simp [P, x, derivative_pow, map_ofNat]
    rw [hder]
    exact (isUnit_iff_ne_zero.mpr (mul_ne_zero (NeZero.ne (2 : K)) hc)).map (algebraMap K A)
  obtain ⟨r, ⟨_, hr⟩, _⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero hP hP'
  have hr' : r ^ 2 = t := sub_eq_zero.mp (by simpa [P] using hr)
  have hmat : (r : Matrix _ _ K) ^ 2 = J := congrArg Subtype.val hr'
  refine ⟨(r : Matrix _ _ K).mulVecLin, ?_⟩
  rw [pow_two] at hmat ⊢
  exact (Matrix.mulVecLin_mul _ _).symm.trans (congrArg Matrix.mulVecLin hmat)

end MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

namespace MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

/-- Glue roots on square-label Jordan blocks and pair up the equal blocks at every other label. -/
private theorem exists_sq_eq_piMap_jordanBlock_of_even {K : Type*} [Field K] [DecidableEq K]
    {n : ℕ} (s : Fin n → ℕ) (a : Fin n → K)
    (hsingle : ∀ i, (∃ c : K, c ^ 2 = a i) →
      ∃ R : Module.End K (Fin (s i) → K), R ^ 2 = (jordanBlock (s i) (a i)).mulVecLin)
    (hpair : ∀ u : K, (¬ ∃ c : K, c ^ 2 = u) → ∀ r : ℕ,
      Even (Fintype.card {i : Fin n // a i = u ∧ s i = r})) :
    ∃ S : Module.End K (∀ i, Fin (s i) → K),
      S ^ 2 = LinearMap.piMap (fun i => (jordanBlock (s i) (a i)).mulVecLin) := by
  classical
  let F (q : K × ℕ) := {i : Fin n // a i = q.1 ∧ s i = q.2}
  let V (q : K × ℕ) := Fin q.2 → K
  let T (q : K × ℕ) : Module.End K (V q) := (jordanBlock q.2 q.1).mulVecLin
  have fiberRoot (q : K × ℕ) : ∃ R : Module.End K (F q → V q),
      ∀ x j, R (R x) j = T q (x j) := by
    by_cases h : ∃ c : K, c ^ 2 = q.1
    · have roots (j : F q) : ∃ R : Module.End K (V q), R ^ 2 = T q := by
        rcases q with ⟨u, r⟩
        rcases j with ⟨i, hu, hr⟩
        change a i = u at hu
        change s i = r at hr
        subst u r
        exact hsingle i h
      choose R hR using roots
      refine ⟨LinearMap.piMap R, fun x j => ?_⟩
      change R j (R j (x j)) = T q (x j)
      simpa only [pow_two, mul_apply_eq_comp] using
        congrArg (fun f : Module.End K (V q) => f (x j)) (hR j)
    · obtain ⟨m, hm⟩ := hpair q.1 h q.2
      let e : (Fin m ⊕ Fin m) ≃ F q := Fintype.equivOfCardEq (by
        simpa only [Fintype.card_sum, Fintype.card_fin] using hm.symm)
      let P (j : F q) : (F q → V q) →ₗ[K] V q := LinearMap.proj j
      -- On two copies the map is `(x, y) ↦ (T q y, x)`, also when `m = 0`.
      let R : Module.End K (F q → V q) := LinearMap.pi fun j =>
        Sum.elim (fun t => T q ∘ₗ P (e (.inr t))) (fun t => P (e (.inl t))) (e.symm j)
      refine ⟨R, fun x j => ?_⟩
      obtain ⟨t, rfl⟩ := e.surjective j
      cases t <;> simp [R, P]
  choose R hR using fiberRoot
  -- `pack` casts the coordinate into its common fiber dimension; `unpack` uses only `rfl`.
  let pack : (∀ i, Fin (s i) → K) →ₗ[K] (∀ q, F q → V q) :=
    { toFun := fun x q j k => x j.val (Fin.cast j.property.2.symm k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let unpack : (∀ q, F q → V q) →ₗ[K] (∀ i, Fin (s i) → K) :=
    { toFun := fun y i => y (a i, s i) ⟨i, rfl, rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have cancel (y : ∀ q, F q → V q) : pack (unpack y) = y := by
    funext ⟨u, r⟩ ⟨i, hu, hr⟩
    change a i = u at hu
    change s i = r at hr
    subst u r
    rfl
  let B := LinearMap.piMap R
  refine ⟨unpack ∘ₗ B ∘ₗ pack, ?_⟩
  apply LinearMap.ext
  intro x
  funext i
  change unpack (B (pack (unpack (B (pack x))))) i = _
  rw [cancel]
  exact hR (a i, s i) (pack x (a i, s i)) ⟨i, rfl, rfl⟩

end MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

open Module LinearMap Matrix
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted
namespace Module.End
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
private theorem pi_jordan_conjugate (T : End K V) {k : ℕ} (d : Fin k → ℕ) (a : Fin k → K)
    (b : Basis (Σ i, Fin (d i + 1)) K V)
    (hb : toMatrix b b T = blockDiagonal' fun i => jordanBlock (d i + 1) (a i)) :
    ∃ e : V ≃ₗ[K] ((i : Fin k) → Fin (d i + 1) → K),
      e.conjRingEquiv T = piMap (fun i => (jordanBlock (d i + 1) (a i)).mulVecLin) := by
  let e := b.equivFun.trans (LinearEquiv.piCurry K fun i (_ : Fin (d i + 1)) => K)
  refine ⟨e, LinearMap.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  change e (T (e.symm (e x))) = _
  rw [e.symm_apply_apply]
  have ht := LinearMap.toMatrix_mulVec_repr b b T x
  rw [hb] at ht
  funext i j
  change b.repr (T x) ⟨i, j⟩ = _
  rw [← congrFun ht ⟨i, j⟩]
  change (∑ p : Σ l, Fin (d l + 1),
    blockDiagonal' (fun l => jordanBlock (d l + 1) (a l)) ⟨i, j⟩ p * b.repr x p) =
    ∑ r, jordanBlock (d i + 1) (a i) j r * b.repr x ⟨i, r⟩
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro h _ hh; simp [blockDiagonal'_apply_ne _ _ _ hh.symm]
  · simp

private theorem jordan_pi_label_ne_zero {k : ℕ} (d : Fin k → ℕ) (a : Fin k → K)
    (hu : IsUnit (piMap (fun i => (jordanBlock (d i + 1) (a i)).mulVecLin))) : ∀ i, a i ≠ 0 := by
  classical
  let B i := (jordanBlock (d i + 1) (a i)).mulVecLin
  have hinj : Function.Injective (piMap B) := ker_eq_bot.mp ((piMap B).isUnit_iff_ker_eq_bot.mp hu)
  intro i hi
  let x : Fin (d i + 1) → K := Pi.single 0 1
  have hx : B i x = 0 := by
    funext j
    change ((jordanBlock (d i + 1) (a i)) *ᵥ (Pi.single 0 1)) j = 0
    rw [mulVec_single_one]
    simp [Matrix.col_apply, jordanBlock_apply, hi]
  let y : (j : Fin k) → Fin (d j + 1) → K := Pi.single i x
  have hy : piMap B y = 0 := by
    funext j
    change B j (y j) = 0
    by_cases h : j = i
    · subst j; simpa [y] using hx
    · simp [y, Pi.single_eq_of_ne h]
  have h := congrFun (congrFun (hinj (hy.trans (map_zero (piMap B)).symm)) i) 0
  simp [y, x] at h

/-- **Square roots in a Jordan basis over a field of characteristic other than two.**
Let $T$ be an invertible endomorphism of a finite-dimensional space over a field $K$ of
characteristic other than two. Given a basis in which the matrix of $T$ is block diagonal with
Jordan blocks, $T$ has a square root over $K$ if and only if, for every nonsquare scalar $u$
and every size $r$, the number of size-$r$ blocks at $u$ is even. There is no parity condition
at square eigenvalues. The root is a linear map and need not be a polynomial in $T$.

Source: N. J. Higham, *Nearness Problems in Numerical Linear Algebra*, PhD thesis (1985),
[§5.4.2, Theorem 5.4.1, p. 137](https://eprints.maths.manchester.ac.uk/2555/1/high85p.pdf#page=146),
for all nonsingular real matrices, without assuming their characteristic polynomials split. The
condition there is even multiplicity for each elementary divisor at a negative real eigenvalue.
On [p. 138](https://eprints.maths.manchester.ac.uk/2555/1/high85p.pdf#page=147), Higham describes
the omitted proof as a modification of Culver's proof for logarithms. The split-operator criterion
over arbitrary fields of characteristic other than two is derived here. -/
public theorem exists_sq_eq_iff_even_jordanBlocks [NeZero (2 : K)] [DecidableEq K]
    (T : End K V) (hu : IsUnit T) {k : ℕ} (d : Fin k → ℕ) (a : Fin k → K)
    (b : Basis (Σ i, Fin (d i + 1)) K V)
    (hb : toMatrix b b T = blockDiagonal' fun i => jordanBlock (d i + 1) (a i)) :
    (∃ S : End K V, S ^ 2 = T) ↔ ∀ u : K, (¬ ∃ c : K, c ^ 2 = u) → ∀ r : ℕ,
      Even (Fintype.card {i : Fin k // a i = u ∧ d i + 1 = r}) := by
  obtain ⟨e, he⟩ := pi_jordan_conjugate T d a b hb
  let U := piMap fun i => (jordanBlock (d i + 1) (a i)).mulVecLin
  change e.conjRingEquiv T = U at he
  have hU : IsUnit U := he ▸ hu.map e.conjRingEquiv.toMonoidHom
  constructor
  · rintro ⟨S, hS⟩ u hns
    have heS : (e.conjRingEquiv S) ^ 2 = U := by rw [← map_pow, hS, he]
    apply even_card_label_size_of_even_sum_min (s := fun i => d i + 1) (fun _ => Nat.succ_pos _) a u
    intro r
    have h := even_finrank_ker_pow_sub_smul_of_sq_eq heS hns r
    exact (finrank_ker_piMap_jordanBlock_sub_smul_pow d a u r) ▸ h
  · intro h
    obtain ⟨R, hR⟩ := exists_sq_eq_piMap_jordanBlock_of_even (fun i => d i + 1) a (fun i hs => by
      obtain ⟨c, hc⟩ := hs
      have hc0 : c ≠ 0 := fun hz => jordan_pi_label_ne_zero d a hU i (by simp [← hc, hz])
      rw [← hc]; exact exists_sq_eq_jordanBlock_mulVecLin (d i) c hc0) h
    refine ⟨e.conjRingEquiv.symm R, e.conjRingEquiv.injective ?_⟩
    rw [map_pow, e.conjRingEquiv.apply_symm_apply, hR, he]

/-- **Square roots of invertible split operators over fields of characteristic other than two.**
Let $T$ be invertible on a finite-dimensional vector space over a field $K$ of characteristic
other than two. Suppose its characteristic polynomial splits over $K$. Then $T$ has a square
root over $K$ exactly when it admits a Jordan basis in which, at every nonsquare scalar, blocks
of each given size occur an even number of times. The sizes in the basis are $d_i+1$.

Source: N. J. Higham, *Nearness Problems in Numerical Linear Algebra*, PhD thesis (1985),
[§5.4.2, Theorem 5.4.1, p. 137](https://eprints.maths.manchester.ac.uk/2555/1/high85p.pdf#page=146),
for the negative-eigenvalue condition on nonsingular real matrices, not restricted to a split
characteristic polynomial. The split version over fields of characteristic other than two is
derived here. -/
public theorem exists_sq_eq_iff_exists_even_jordanBasis [NeZero (2 : K)] [DecidableEq K]
    [FiniteDimensional K V] (T : End K V) (hu : IsUnit T) (hs : T.charpoly.Splits) :
    (∃ S : End K V, S ^ 2 = T) ↔ ∃ (k : ℕ) (d : Fin k → ℕ) (a : Fin k → K)
      (b : Basis (Σ i, Fin (d i + 1)) K V),
      toMatrix b b T = blockDiagonal' (fun i => jordanBlock (d i + 1) (a i)) ∧
      ∀ u : K, (¬ ∃ c : K, c ^ 2 = u) → ∀ r : ℕ,
        Even (Fintype.card {i : Fin k // a i = u ∧ d i + 1 = r}) := by
  constructor
  · intro h
    obtain ⟨k, d, a, b, _, _, hb⟩ := T.exists_jordanBasis_of_charpoly_splits hs
    exact ⟨k, d, a, b, hb, (exists_sq_eq_iff_even_jordanBlocks T hu d a b hb).mp h⟩
  · rintro ⟨k, d, a, b, hb, h⟩
    exact (exists_sq_eq_iff_even_jordanBlocks T hu d a b hb).mpr h

end Module.End
