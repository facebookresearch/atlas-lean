/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.JordanBlock
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Jordan block sizes under polynomial evaluation -/

open Module LinearMap Polynomial
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

namespace Matrix

variable {K : Type*} [Field K]

private lemma shift_apply (m : ℕ) (a : K) (x : Fin m → K) (i : Fin m) :
    (((jordanBlock m a).mulVecLin - a • 1) x) i =
      if h : i.val + 1 < m then x ⟨i.val + 1, h⟩ else 0 := by
  classical
  change (∑ j : Fin m, jordanBlock m a i j * x j) - a * x i = _
  have hrow (j : Fin m) : jordanBlock m a i j * x j =
      (if i.val + 1 = j.val then x j else 0) + (if i = j then a * x j else 0) := by
    by_cases hij : i = j
    · subst j
      simp [jordanBlock_apply]
    · by_cases hs : i.val + 1 = j.val <;> simp [jordanBlock_apply, hij, hs]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib]
  by_cases hi : i.val + 1 < m
  · have he (j : Fin m) : i.val + 1 = j.val ↔ (⟨i.val + 1, hi⟩ : Fin m) = j := by
      rw [Fin.ext_iff]
    simp [he, hi]
  · have hne (j : Fin m) : i.val + 1 ≠ j.val := by have := j.isLt; omega
    simp [hne, hi]

private lemma shift_pow_apply (m : ℕ) (a : K) (k : ℕ) (x : Fin m → K) (i : Fin m) :
    ((((jordanBlock m a).mulVecLin - a • 1) ^ k) x) i =
      if h : i.val + k < m then x ⟨i.val + k, h⟩ else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, shift_apply]
    by_cases hi : i.val + 1 < m
    · rw [dite_eq_left hi, ih]
      have he : i.val + 1 + k = i.val + (k + 1) := by omega
      simp only [he]
    · rw [dite_eq_right hi, dite_eq_right (by omega)]

private lemma mem_ker_shift_pow_iff (m : ℕ) (a : K) (k : ℕ) (x : Fin m → K) :
    x ∈ LinearMap.ker (((jordanBlock m a).mulVecLin - a • 1) ^ k) ↔
      ∀ j : Fin m, k ≤ j.val → x j = 0 := by
  constructor
  · intro hx j hj
    let i : Fin m := ⟨j.val - k, by have := j.isLt; omega⟩
    have hij : i.val + k = j.val := Nat.sub_add_cancel hj
    have hx' := congrFun (LinearMap.mem_ker.mp hx) i
    simpa [shift_pow_apply, hij] using hx'
  · intro hx
    apply LinearMap.mem_ker.mpr
    funext i
    rw [shift_pow_apply]
    split
    · exact hx _ (Nat.le_add_left ..)
    · rfl

private lemma shift_power_nullity (m : ℕ) (a : K) (k : ℕ) :
    finrank K (LinearMap.ker (((jordanBlock m a).mulVecLin - a • 1) ^ k)) = min m k := by
  let e : LinearMap.ker (((jordanBlock m a).mulVecLin - a • 1) ^ k) ≃ₗ[K] (Fin (min m k) → K) :=
    { toFun := fun x i => x.val (i.castLE (Nat.min_le_left m k))
      invFun := fun y => ⟨fun j => if h : j.val < min m k then y ⟨j.val, h⟩ else 0, by
        apply (mem_ker_shift_pow_iff m a k _).mpr
        intro j hj
        exact dite_eq_right (by omega)⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext j
        by_cases h : j.val < min m k
        · exact dite_eq_left h
        · dsimp only
          rw [dite_eq_right h]
          exact ((mem_ker_shift_pow_iff m a k _).mp x.property j (by have := j.isLt; omega)).symm
      right_inv := by
        intro y
        funext i
        exact dite_eq_left i.isLt
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact e.finrank_eq.trans (Module.finrank_fin_fun K)

private lemma shift_nilpotent (m : ℕ) (a : K) :
    IsNilpotent ((jordanBlock m a).mulVecLin - a • 1) := by
  refine ⟨m, LinearMap.ext fun x => ?_⟩
  funext i
  rw [shift_pow_apply, dite_eq_right (by omega)]
  rfl

section PolynomialUnit

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- If `J - a • 1` is nilpotent, every polynomial nonzero at `a` evaluates to a unit at `J`. -/
private lemma isUnit_aeval_of_eval_ne_zero (J : Module.End K V) (a : K) (q : K[X])
    (hn : IsNilpotent (J - a • 1)) (hq : q.eval a ≠ 0) : IsUnit (aeval J q) := by
  obtain ⟨N, hN⟩ := hn
  have hc : IsCoprime (X - C a) q :=
    ((irreducible_X_sub_C a).isCoprime_or_dvd q).resolve_right fun h ↦ hq (dvd_iff_isRoot.mp h)
  obtain ⟨u, v, h⟩ : IsCoprime ((X - C a) ^ N) q := hc.pow_left
  have hv : aeval J v * aeval J q = 1 := by
    simpa only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, hN, mul_zero, zero_add, map_one] using (aeval J).congr_arg h
  exact ⟨⟨aeval J q, aeval J v, by rwa [← map_mul, mul_comm q v, map_mul], hv⟩, rfl⟩

/-- The root multiplicity of `p - C (p.eval a)` rescales the exponent of the nilpotent shift. -/
private lemma ker_shifted_aeval_pow_eq [FiniteDimensional K V] (J : Module.End K V) (a : K)
    (p : K[X]) (hp : p - C (p.eval a) ≠ 0) (hn : IsNilpotent (J - a • 1)) (k : ℕ) :
    LinearMap.ker ((aeval J p - p.eval a • 1) ^ k) =
      LinearMap.ker ((J - a • 1) ^ ((p - C (p.eval a)).rootMultiplicity a * k)) := by
  let f := p - C (p.eval a)
  obtain ⟨q, hfac, hq⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  have hunit := isUnit_aeval_of_eval_ne_zero J a q hn (fun h ↦ hq (dvd_iff_isRoot.mpr h))
  have hpow : f ^ k = q ^ k * (X - C a) ^ (f.rootMultiplicity a * k) := calc
    f ^ k = ((X - C a) ^ f.rootMultiplicity a * q) ^ k := congrArg (· ^ k) hfac
    _ = q ^ k * (X - C a) ^ (f.rootMultiplicity a * k) := by rw [mul_pow, ← pow_mul, mul_comm]
  have heq : (aeval J p - p.eval a • 1) ^ k = (aeval J q) ^ k *
      (J - a • 1) ^ (f.rootMultiplicity a * k) := by
    simpa only [f, map_pow, map_sub, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one]
      using (aeval J).congr_arg hpow
  rw [heq]
  exact LinearMap.ker_comp_of_ker_eq_bot _ ((LinearMap.isUnit_iff_ker_eq_bot _).mp (hunit.pow k))

end PolynomialUnit

-- The staircase with slope d stops after m coordinates have been reached.
private theorem nullity_profile_counts {m d : ℕ} (hd : 0 < d) :
    let q := m / d
    let r := m % d
    let n (k : ℕ) := min m (d * k)
    (∀ k, n k = r * min k (q + 1) + (d - r) * min k q) ∧
    ∀ j, (n (j + 1) - n j) - (n (j + 2) - n (j + 1)) =
      (if j + 1 = q then d - r else 0) + (if j + 1 = q + 1 then r else 0) := by
  intro q r n
  have hr : r < d := Nat.mod_lt _ hd
  have hm : r + d * q = m := Nat.mod_add_div m d
  have hpart : r + (d - r) = d := by omega
  have hsat : m ≤ d * (q + 1) := by rw [Nat.mul_succ]; omega
  have hlow {k : ℕ} (hk : k ≤ q) : n k = d * k :=
    min_eq_right ((Nat.mul_le_mul_left d hk).trans (by omega))
  have hhigh {k : ℕ} (hk : q < k) : n k = m :=
    min_eq_left (hsat.trans (Nat.mul_le_mul_left d hk))
  constructor
  · intro k
    by_cases hk : k ≤ q
    · rw [hlow hk, min_eq_left (show k ≤ q + 1 by omega), min_eq_left hk, ← Nat.add_mul, hpart]
    · rw [hhigh (by omega), min_eq_right (show q + 1 ≤ k by omega), min_eq_right (by omega : q ≤ k),
        Nat.mul_succ]
      calc
        m = r + (r + (d - r)) * q := by rw [hpart, hm]
        _ = _ := by ring
  · have step (k : ℕ) : n (k + 1) - n k = if k < q then d else if k = q then r else 0 := by
      rcases lt_trichotomy k q with h | h | h
      · rw [hlow h, hlow h.le, ite_eq_left h, Nat.mul_succ]; omega
      · subst k; rw [hhigh (by omega), hlow le_rfl, ite_eq_right (by omega), ite_eq_left rfl]; omega
      · rw [hhigh h, hhigh (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          Nat.sub_self]
    intro j
    rw [step (j + 1), step j]
    split_ifs <;> omega

private theorem clamp_mul (m e k : ℕ) : min m (e * k) = min m (min m e * k) := by
  rcases le_total e m with h | h
  · rw [min_eq_right h]
  · rw [min_eq_left h]
    rcases k with _ | k
    · simp
    · rw [min_eq_left (h.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))),
        min_eq_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))]

/-- **Jordan block sizes of a polynomial evaluated on a single Jordan block.**
Let $J$ be a size-$m$ Jordan block at $a$, with $m>0$, and let $p$ be a nonconstant polynomial.
Set $d$ to the smaller of $m$ and the order of vanishing of $p(X)-p(a)$ at $a$. Write
$m=qd+r$ with $0≤r<d$. Then $p(J)$ has $r$ blocks of size $q+1$ and $d-r$ blocks of size $q$,
all at $p(a)$. This is expressed through the nullities $n_k$ of the powers of $B=p(J)-p(a)I$:
$B$ is nilpotent, $n_k=\min(m,dk)$, and this equals the sum of the displayed blocks' nullities.
The number of blocks of size $j+1$ is $(n_{j+1}-n_j)-(n_{j+2}-n_{j+1})$.

Source: P. J. Psarrakos, *On the $m$th roots of a complex matrix*, Electron. J. Linear Algebra
**9** (2002), 32–41, [DOI](https://doi.org/10.13001/1081-3810.1071), §3, property (P2), p. 38,
records that the $k$th nullity increment counts the zero-eigenvalue blocks of size at least $k$
for a complex matrix. The polynomial block-size and nullity formulas over an arbitrary field are
derived here.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 9, §4.3. -/
public theorem jordanBlock_aeval_nullity_profile {m : ℕ} (hm : 0 < m) (a : K) (p : K[X])
    (hp : 0 < p.natDegree) :
    let J : End K (Fin m → K) := (jordanBlock m a).mulVecLin
    let B := aeval J p - p.eval a • 1
    let d := min m ((p - C (p.eval a)).rootMultiplicity a)
    let q := m / d
    let r := m % d
    let n (k : ℕ) := finrank K (ker (B ^ k))
    0 < d ∧ IsNilpotent B ∧ (∀ k, n k = min m (d * k)) ∧
      (∀ k, n k = r * min k (q + 1) + (d - r) * min k q) ∧
      ∀ j, (n (j + 1) - n j) - (n (j + 2) - n (j + 1)) =
        (if j + 1 = q then d - r else 0) + (if j + 1 = q + 1 then r else 0) := by
  intro J B d q r n
  have hne : p - C (p.eval a) ≠ 0 := by
    intro hz
    have h := congrArg natDegree hz
    simp only [natDegree_sub_C, natDegree_zero] at h; omega
  have he : 0 < (p - C (p.eval a)).rootMultiplicity a :=
    (rootMultiplicity_pos hne).mpr (by simp [IsRoot])
  have hd : 0 < d := lt_min hm he
  have nullity (k : ℕ) : n k = min m (d * k) := by
    change finrank K (ker ((aeval J p - p.eval a • 1) ^ k)) = _
    rw [ker_shifted_aeval_pow_eq J a p hne (shift_nilpotent m a) k, shift_power_nullity]
    exact clamp_mul ..
  have hzero : B ^ m = 0 := by
    apply LinearMap.ker_eq_top.mp <| Submodule.eq_top_of_finrank_eq ?_
    change n m = finrank K (Fin m → K)
    rw [nullity, min_eq_left (Nat.le_mul_of_pos_left _ hd), Module.finrank_fin_fun]
  obtain ⟨hs, hc⟩ := nullity_profile_counts (m := m) hd
  exact ⟨hd, ⟨m, hzero⟩, nullity, fun k => (nullity k).trans (hs k), fun j => by
    rw [nullity, nullity, nullity]; exact hc j⟩

end Matrix
