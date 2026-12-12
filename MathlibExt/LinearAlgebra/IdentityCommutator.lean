/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Matrix.Block
public import MathlibExt.LinearAlgebra.Matrix.JordanBlock
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Ideal.Quotient.Operations
import MathlibExt.LinearAlgebra.InvariantFactorDecomposition

/-!
# Identity as an additive commutator with a fixed operator

A map on `K[X]/(f)` whose commutator with multiplication by `X` is the identity has to act
on a polynomial class as formal differentiation plus multiplication by the image of `1` under
the map. This forces `f` to divide its derivative. Conversely, when the derivative vanishes,
formal differentiation is well-defined on the quotient and gives a witness. Extracting diagonal
blocks shows that an arbitrary witness cannot avoid any of these cyclic obstructions.
-/

open Polynomial

/-- Multiplication by the class of `X` on a cyclic polynomial quotient has identity
as a commutator exactly when the defining polynomial has zero formal derivative. -/
private theorem Polynomial.exists_commutator_lmul_X_eq_one_iff_derivative_eq_zero
    {K : Type*} [Field K] (f : K[X]) :
    let I := Ideal.span ({f} : Set K[X])
    let Q := K[X] ⧸ I
    let T := Algebra.lmul K Q (Ideal.Quotient.mk I X)
    (∃ D : Module.End K Q, D * T - T * D = 1) ↔ f.derivative = 0 := by
  intro I Q T
  let π := Ideal.Quotient.mk I
  have hf : π f = 0 := Ideal.Quotient.mk_singleton_self f
  constructor
  · rintro ⟨D, hD⟩
    have hX (q : Q) : D (π X * q) = q + π X * D q := by
      apply sub_eq_iff_eq_add.mp
      exact DFunLike.congr_fun hD q
    have hC (a : K) : D (π (C a)) = π (C a) * D 1 := by
      have hsmul (q : Q) : a • q = π (C a) * q := Algebra.smul_def a q
      simpa only [hsmul, mul_one] using D.map_smul a (1 : Q)
    have hpoly (p : K[X]) : D (π p) = π p * D 1 + π p.derivative := by
      induction p using Polynomial.recOnHornerConst with
      | hC a => simp [hC]
      | ha p a _ _ _ ih =>
        simp only [map_add, derivative_C, add_zero, add_mul, ih, hC]
        abel
      | hX p _ ih =>
        rw [mul_comm p X, derivative_mul, map_mul, hX, ih]
        simp only [derivative_X, one_mul, map_add, map_mul]
        ring
    apply Polynomial.dvd_derivative_iff.mp
    apply (Ideal.Quotient.eq_zero_iff_dvd f _).mp
    simpa only [hf, map_zero, zero_mul, zero_add] using (hpoly f).symm
  · intro hf'
    let δ := (Ideal.Quotient.mkₐ K I).toLinearMap.comp derivative
    have hker : I.restrictScalars K ≤ LinearMap.ker δ := by
      intro p hp
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp (show p ∈ I from hp)
      change π (derivative (f * r)) = 0
      simp [derivative_mul, hf', hf]
    let D : Module.End K Q := (I.restrictScalars K).liftQ δ hker
    have hmk (p : K[X]) : D (π p) = π p.derivative := rfl
    refine ⟨D, LinearMap.ext fun q ↦ ?_⟩
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change D (π X * π p) - π X * D (π p) = π p
    rw [← map_mul, hmk, hmk]
    simp [derivative_mul]

namespace LinearMap

variable {K : Type*} [Semiring K]

/-- A coordinatewise endomorphism is the right entry of an identity commutator exactly
when every coordinate endomorphism is. The product may have any index type. -/
private theorem exists_mul_sub_mul_eq_one_piMap_iff {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (T : ∀ i, Module.End K (V i)) :
    (∃ D : Module.End K (∀ i, V i), D * piMap T - piMap T * D = 1) ↔
      ∀ i, ∃ d : Module.End K (V i), d * T i - T i * d = 1 := by
  classical
  constructor
  · rintro ⟨D, hD⟩ i
    refine ⟨(proj i).comp (D.comp (single K V i)), LinearMap.ext fun x ↦ ?_⟩
    have hs : piMap T (Pi.single i x) = Pi.single i (T i x) := by
      funext j
      change T j (Pi.single i x j) = Pi.single i (T i x) j
      by_cases hj : j = i
      · subst j
        simp
      · simp [Pi.single_eq_of_ne hj]
    have hx := congrFun (LinearMap.congr_fun hD (Pi.single i x)) i
    change D (piMap T (Pi.single i x)) i - T i (D (Pi.single i x) i) = Pi.single i x i at hx
    rw [hs, Pi.single_eq_same] at hx
    exact hx
  · intro h
    choose d hd using h
    refine ⟨piMap d, LinearMap.ext fun x ↦ funext fun i ↦ ?_⟩
    exact LinearMap.congr_fun (hd i) (x i)

/-- An intertwining linear equivalence transports witnesses of the identity commutator
in both directions. -/
private theorem exists_mul_sub_mul_eq_one_iff_of_intertwining {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (A : Module.End K V) (B : Module.End K W)
    (h : ∀ x, e (A x) = B (e x)) :
    (∃ D : Module.End K V, D * A - A * D = 1) ↔
      ∃ D' : Module.End K W, D' * B - B * D' = 1 := by
  have hAB : e.conjRingEquiv A = B := by
    apply LinearMap.ext
    intro y
    change e (A (e.symm y)) = B y
    simpa only [e.apply_symm_apply] using h (e.symm y)
  rw [← hAB]
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨e.conjRingEquiv D, ?_⟩
    simpa only [map_sub, map_mul, map_one] using congrArg e.conjRingEquiv hD
  · rintro ⟨D', hD'⟩
    refine ⟨e.conjRingEquiv.symm D', ?_⟩
    simpa only [map_sub, map_mul, map_one, RingEquiv.symm_apply_apply] using
      congrArg e.conjRingEquiv.symm hD'

end LinearMap

namespace MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

/-- The identity is an additive commutator with a single Jordan block exactly when the
size of the block vanishes in the field. This includes the empty block. -/
private theorem exists_sub_mul_jordanBlock_eq_one_iff {K : Type*} [Field K] (n : ℕ) (a : K) :
    (∃ D : Module.End K (Fin n → K),
      D * (jordanBlock n a).mulVecLin - (jordanBlock n a).mulVecLin * D = 1) ↔ (n : K) = 0 := by
  classical
  constructor
  · rintro ⟨D, hD⟩
    have h := congrArg (LinearMap.trace K (Fin n → K)) hD
    rw [map_sub, LinearMap.trace_mul_comm K D, sub_self, LinearMap.trace_one] at h
    simpa using h.symm
  · intro hn
    let S : Matrix (Fin n) (Fin n) K := fun i j ↦ if i.val + 1 = j.val then 1 else 0
    let B : Matrix (Fin n) (Fin n) K := fun i j ↦ if j.val + 1 = i.val then -(i.val : K) else 0
    have hJ : jordanBlock n a = a • (1 : Matrix (Fin n) (Fin n) K) + S := by
      ext i j
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst j
        simp [jordanBlock_apply, S]
      · simp [jordanBlock_apply, S, hij]
    have hBS (i j : Fin n) : (B * S) i j = if i = j then -(i.val : K) else 0 := by
      rw [Matrix.mul_apply]
      by_cases hi : i.val = 0
      · simp [B, hi]
      · let k : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
        have hk : k.val + 1 = i.val := by dsimp [k]; omega
        rw [Finset.sum_eq_single k]
        · simp [B, S, hk, Fin.val_inj, mul_ite]
        · intro b _ hbk
          have hb : b.val + 1 ≠ i.val := fun h ↦ hbk (Fin.ext (by omega))
          simp [B, hb]
        · simp
    have hSB (i j : Fin n) : (S * B) i j = if i = j then -((i.val : K) + 1) else 0 := by
      rw [Matrix.mul_apply]
      by_cases hi : i.val + 1 < n
      · let k : Fin n := ⟨i.val + 1, hi⟩
        rw [Finset.sum_eq_single k]
        · simp [S, B, k, Fin.val_inj, eq_comm]
        · intro b _ hbk
          have hb : i.val + 1 ≠ b.val := fun h ↦ hbk (Fin.ext h.symm)
          simp [S, hb]
        · simp
      · have h (k : Fin n) : i.val + 1 ≠ k.val := by have := k.isLt; omega
        have hlast : i.val.succ = n := by have := i.isLt; omega
        have hz : (i.val : K) + 1 = 0 := by rw [← Nat.cast_succ, hlast, hn]
        simp [S, h, hz]
    have hmat : B * jordanBlock n a - jordanBlock n a * B = 1 := by
      rw [hJ, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
        add_sub_add_left_eq_sub]
      ext i j
      rw [Matrix.sub_apply, hBS, hSB, Matrix.one_apply]
      split_ifs <;> simp
    let E := Matrix.toLinAlgEquiv' (n := Fin n) (R := K)
    refine ⟨E B, ?_⟩
    change E B * E (jordanBlock n a) - E (jordanBlock n a) * E B = 1
    simpa only [map_sub, map_mul, map_one] using congrArg E hmat

end MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

open Polynomial Module LinearMap Matrix
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Testing an identity commutator on a given cyclic presentation.**
Let $T$ be an endomorphism over a field $K$, and suppose its polynomial module has been identified
with a finite product of $K[X]/(f_i)$, with $X$ acting by $T$. There exists a $K$-linear map $D$
with $DT-TD=I$ if and only if $f_i'=0$ for every index. No divisibility ordering or monic
normalization is required for the supplied presentation.

Source: The Stacks Project, [Lemma 10.131.9, Tag 00RU](https://stacks.math.columbia.edu/tag/00RU),
for the conormal sequence describing differentials of a quotient. The criterion for the fixed
operator on a cyclic presentation is derived here. -/
public theorem exists_identityCommutator_iff_of_cyclicPresentation (T : End K V) {k : ℕ}
    (f : Fin k → K[X])
    (e : AEval' T ≃ₗ[K[X]] ∀ i, K[X] ⧸ Ideal.span ({f i} : Set K[X])) :
    (∃ D : End K V, D * T - T * D = 1) ↔ ∀ i, (f i).derivative = 0 := by
  let Q i := K[X] ⧸ Ideal.span ({f i} : Set K[X])
  let B (i : Fin k) : End K (Q i) := Algebra.lmul K (Q i) (Ideal.Quotient.mk _ X)
  let E := (AEval'.of T).trans (e.restrictScalars K)
  have intertwine (x : V) : E (T x) = piMap B (E x) := by
    change e (AEval'.of T (T x)) = _
    rw [← AEval'.X_smul_of, map_smul]
    rfl
  rw [exists_mul_sub_mul_eq_one_iff_of_intertwining E T (piMap B) intertwine,
    exists_mul_sub_mul_eq_one_piMap_iff]
  exact forall_congr' fun i =>
    Polynomial.exists_commutator_lmul_X_eq_one_iff_derivative_eq_zero (f i)

/-- **Invariant factors decide whether a fixed operator has identity as an additive commutator.**
Let $T$ be an endomorphism of a finite-dimensional vector space over a field $K$. There is an
endomorphism $D$ with $DT-TD=I$ exactly when the polynomial module of $T$ admits a cyclic
presentation by monic nonunit invariant factors in divisibility order, all of whose formal
derivatives are zero. The variable $X$ acts by $T$; the presentation may be empty. No splitting
or perfection hypothesis is imposed on the field.

Source: The Stacks Project, [Lemma 10.131.9, Tag 00RU](https://stacks.math.columbia.edu/tag/00RU),
for the conormal exact sequence of a quotient. The application to differentiation on cyclic
polynomial quotients and the fixed-operator commutator criterion are derived here. -/
public theorem exists_identityCommutator_iff_invariantFactors [FiniteDimensional K V]
    (T : End K V) :
    (∃ D : End K V, D * T - T * D = 1) ↔
      ∃ (k : ℕ) (f : Fin k → K[X]), (∀ i, (f i).Monic ∧ ¬ IsUnit (f i)) ∧
        (∀ i j, i ≤ j → f i ∣ f j) ∧
        Nonempty (AEval' T ≃ₗ[K[X]] ∀ i, K[X] ⧸ Ideal.span ({f i} : Set K[X])) ∧
        ∀ i, (f i).derivative = 0 := by
  classical
  constructor
  · intro hD
    obtain ⟨r, k, a, hn, hu, hd, ⟨u⟩⟩ :=
      MathlibExt.LinearAlgebra.InvariantFactors.exists_invariantFactorDecomposition (R := K[X])
        (AEval' T)
    have hkill (x : AEval' T) : T.charpoly • x = 0 := by
      apply (AEval'.of T).symm.injective
      rw [AEval.of_symm_smul, T.aeval_self_charpoly, zero_smul, map_zero]
    have : IsEmpty (Fin r) := ⟨fun i => by
      obtain ⟨x, hx⟩ := u.surjective ((fun _ => 1), 0)
      have he := congrArg (fun y => (u y).1 i) (hkill x)
      exact T.charpoly_monic.ne_zero (by simpa [map_smul, hx] using he)⟩
    let f i := normalize (a i)
    let e₀ := u.trans LinearEquiv.uniqueProd
    let e : AEval' T ≃ₗ[K[X]] ∀ i, K[X] ⧸ Ideal.span ({f i} : Set K[X]) :=
      e₀.trans (LinearEquiv.piCongrRight fun i => Submodule.quotEquivOfEq _ _
        (Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize (a i))))
    refine ⟨k, f, fun i => ⟨monic_normalize (hn i), ?_⟩, ?_, ⟨e⟩,
      (exists_identityCommutator_iff_of_cyclicPresentation T f e).mp hD⟩
    · exact fun h => hu i ((associated_normalize (a i)).isUnit_iff.mpr h)
    · exact fun i j hij => normalize_dvd_iff.mpr (dvd_normalize_iff.mpr (hd i j hij))
  · rintro ⟨k, f, _, _, ⟨e⟩, h⟩
    exact (exists_identityCommutator_iff_of_cyclicPresentation T f e).mpr h

/-- **Identity commutators in Jordan coordinates are governed by individual block lengths.**
Let $T$ be an endomorphism over a field $K$, with a basis in which its matrix is a block diagonal
of Jordan blocks. There exists an endomorphism $D$ with $DT-TD=I$ exactly when
the characteristic of $K$ divides the size of every block. In characteristic zero, a size is
divisible by zero only if it is zero. The condition is per block, not just on total dimension.

Source: The Jordan-basis criterion is proved here by taking the trace on each block and
constructing a weighted shift when its size vanishes in the field. -/
public theorem exists_identityCommutator_iff_of_jordanBasis (T : End K V) {k : ℕ}
    (s : Fin k → ℕ) (a : Fin k → K) (b : Basis (Σ i, Fin (s i)) K V)
    (hb : toMatrix b b T = blockDiagonal' fun i => jordanBlock (s i) (a i)) :
    (∃ D : End K V, D * T - T * D = 1) ↔ ∀ i, ringChar K ∣ s i := by
  let B (i : Fin k) := (jordanBlock (s i) (a i)).mulVecLin
  let e := b.equivFun.trans (LinearEquiv.piCurry K fun i (_ : Fin (s i)) => K)
  have intertwine (x : V) : e (T x) = piMap B (e x) := by
    have he := LinearMap.toMatrix_mulVec_repr b b T x
    rw [hb] at he
    funext i j
    change b.repr (T x) ⟨i, j⟩ = _
    rw [← congrFun he ⟨i, j⟩]
    change (∑ q : Σ l, Fin (s l),
      blockDiagonal' (fun l => jordanBlock (s l) (a l)) ⟨i, j⟩ q * b.repr x q) =
      ∑ l, jordanBlock (s i) (a i) j l * b.repr x ⟨i, l⟩
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp
    · intro h _ hh; simp [blockDiagonal'_apply_ne _ _ _ hh.symm]
    · simp
  rw [exists_mul_sub_mul_eq_one_iff_of_intertwining e T (piMap B) intertwine,
    exists_mul_sub_mul_eq_one_piMap_iff]
  exact forall_congr' fun i => (exists_sub_mul_jordanBlock_eq_one_iff (s i) (a i)).trans
    (CharP.cast_eq_zero_iff K (ringChar K) (s i))

end Module.End
