/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import MathlibExt.LinearAlgebra.Matrix.JordanBlock
public import MathlibExt.LinearAlgebra.Matrix.SpectralProjectors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Tactic.Abel


/-!
# Spectral projectors of a square matrix

Spectral projectors onto the maximal generalized eigenspaces of a complex square matrix,
including their algebraic identities, Jordan-basis formulas, simple-eigenvalue formulas,
and least positive nilpotency exponents.

Source: Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition, SIAM,
2011, §1.8.2, equations (1.16)–(1.19) and the uniqueness remark after (1.18).
-/

namespace MathlibExt.Analysis.SpectralProjectors

open MathlibExt.LinearAlgebra.SpectralProjectors
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted (jordanBlock jordanBlock_apply)

private theorem chain_power {V : Type*} [AddCommGroup V] [Module ℂ V]
    (g : Module.End ℂ V) (s : ℕ) (b : Fin s → V)
    (hzero : ∀ r, r.val = 0 → g (b r) = 0)
    (hpred : ∀ r (hr : 0 < r.val), g (b r) = b ⟨r.val - 1, by omega⟩)
    (k : ℕ) (r : Fin s) :
    (g ^ k) (b r) = if h : k ≤ r.val then b ⟨r.val - k, by omega⟩ else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' g k, mul_apply_eq_comp, ih]
    by_cases hk : k ≤ r.val
    · rw [dite_eq_left hk]
      by_cases hs : k + 1 ≤ r.val
      · rw [dite_eq_left hs, hpred _ (by change 0 < r.val - k; omega)]
        congr 1
      · rw [dite_eq_right hs, hzero _ (by change r.val - k = 0; omega)]
    · rw [dite_eq_right hk, map_zero, dite_eq_right (by omega)]

private theorem jordan_shift_single (s : ℕ) (μ : ℂ) (r : Fin s) :
    (jordanBlock s μ - μ • 1).mulVec
      (Pi.single r 1) =
      if hr : 0 < r.val then Pi.single ⟨r.val - 1, by omega⟩ 1 else 0 := by
  ext t
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_single_one]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.col_apply, jordanBlock_apply]
  by_cases htr : t = r
  · subst t
    by_cases hr : 0 < r.val
    · have hp : (⟨r.val - 1, by omega⟩ : Fin s) ≠ r := by
        intro he
        have := congrArg Fin.val he
        simp only at this
        omega
      simp [hr, hp]
    · simp [hr]
  · by_cases hr : 0 < r.val
    · have he : t.val + 1 = r.val ↔ t = (⟨r.val - 1, by omega⟩ : Fin s) := by
        constructor
        · intro ht
          apply Fin.ext
          simp only
          omega
        · intro ht
          have := congrArg Fin.val ht
          simp only at this
          omega
      simp [hr, Pi.single_apply, htr, he]
    · have hn : ¬ t.val + 1 = r.val := by omega
      simp [hr, hn, htr]

private theorem reindex_jordan_shift_single {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℕ) (s : Fin k → ℕ) (ρ : Fin k → ℂ) (e : (Σ j, Fin (s j)) ≃ n)
    (j : Fin k) (r : Fin (s j)) :
    (Matrix.reindex e e (Matrix.blockDiagonal' (fun j ↦
      jordanBlock (s j) (ρ j))) -
      ρ j • 1).mulVec (Pi.single (e ⟨j, r⟩) 1) =
      if hr : 0 < r.val then Pi.single (e ⟨j, ⟨r.val - 1, by omega⟩⟩) 1 else 0 := by
  ext t
  obtain ⟨⟨a, t⟩, rfl⟩ := e.surjective t
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases ha : a = j
  · subst a
    rw [Matrix.blockDiagonal'_apply_eq]
    have he := congrFun (jordan_shift_single (s j) (ρ j) r) t
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_single_one] at he
    simp only [Matrix.col_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at he
    by_cases hr : 0 < r.val
    · simpa [hr, Pi.single_apply, Equiv.apply_eq_iff_eq] using he
    · simpa [hr, Pi.single_apply, Equiv.apply_eq_iff_eq] using he
  · rw [Matrix.blockDiagonal'_apply_ne (fun j ↦
      jordanBlock (s j) (ρ j)) t r ha]
    have hne : e ⟨a, t⟩ ≠ e ⟨j, r⟩ := by
      intro he
      exact ha (congrArg Sigma.fst (e.injective he))
    by_cases hr : 0 < r.val
    · have hnp : e ⟨a, t⟩ ≠ e ⟨j, ⟨r.val - 1, by omega⟩⟩ := by
        intro he
        exact ha (congrArg Sigma.fst (e.injective he))
      simp [hr, hne, hnp]
    · simp [hr, hne]

private theorem commute_projector {ι V : Type*} [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V) (μ : ι → ℂ)
    (h : DirectSum.IsInternal (fun i ↦ f.maxGenEigenspace (μ i))) (i : ι) :
    Commute f (projector f μ h i) := by
  classical
  let E : ι → Submodule ℂ V := fun j ↦ f.maxGenEigenspace (μ j)
  let _ : DirectSum.Decomposition E := h.chooseDecomposition
  apply DirectSum.decompose_lhom_ext E
  intro j
  apply LinearMap.ext
  intro x
  change f (projector f μ h i (x : V)) = projector f μ h i (f (x : V))
  have hx := Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) (μ j) x.property
  by_cases hij : i = j
  · subst j
    rw [projector_eq_self_of_mem f μ h x.property, projector_eq_self_of_mem f μ h hx]
  · rw [projector_eq_zero_of_mem f μ h (fun hji ↦ hij hji.symm) x.property, map_zero,
      projector_eq_zero_of_mem f μ h (fun hji ↦ hij hji.symm) hx]

private theorem left_dot_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (v : n → ℂ) (a μ : ℂ)
    (hv : Matrix.vecMul v A = a • v) (k : ℕ) (x : n → ℂ) :
    dotProduct v (((Matrix.toLinAlgEquiv' A - μ • 1) ^ k) x) =
      (a - μ) ^ k * dotProduct v x := by
  let g : Module.End ℂ (n → ℂ) := Matrix.toLinAlgEquiv' A - μ • 1
  change dotProduct v ((g ^ k) x) = (a - μ) ^ k * dotProduct v x
  induction k with
  | zero => simp only [pow_zero, one_apply_eq_self, one_mul]
  | succ k ih =>
    rw [pow_succ' g k, mul_apply_eq_comp]
    change dotProduct v (A.mulVec ((g ^ k) x) - μ • ((g ^ k) x)) = _
    rw [dotProduct_sub, Matrix.dotProduct_mulVec, hv, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    rw [← sub_mul, ih, ← mul_assoc, ← pow_succ']

private theorem projector_shift_pow {ι V : Type*} [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V) (μ : ι → ℂ)
    (h : DirectSum.IsInternal (fun i ↦ f.maxGenEigenspace (μ i)))
    (i : ι) (k : ℕ) (x : V) :
    (((f - μ i • 1) * projector f μ h i) ^ (k + 1)) x =
      ((f - μ i • 1) ^ (k + 1)) (projector f μ h i x) := by
  let g := f - μ i • 1
  let p := projector f μ h i
  have hfg : Commute f g :=
    (Commute.refl f).sub_right ((Commute.one_right f).smul_right (μ i))
  have hm (m : ℕ) : (g ^ m) (p x) ∈ f.maxGenEigenspace (μ i) :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (hfg.pow_right m) (μ i)
      (projector_apply_mem f μ h i x)
  change ((g * p) ^ (k + 1)) x = (g ^ (k + 1)) (p x)
  induction k with
  | zero => simp only [Nat.zero_add, pow_one, mul_apply_eq_comp]
  | succ k ih =>
    rw [pow_succ' (g * p), mul_apply_eq_comp, ih, mul_apply_eq_comp]
    rw [projector_eq_self_of_mem f μ h (hm (k + 1))]
    rw [pow_succ' g (k + 1), mul_apply_eq_comp]

private theorem index_le_of_maxGenEigenspace_eq {V : Type*}
    [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V) (μ : ℂ) (k : ℕ)
    (he : f.maxGenEigenspace μ = f.genEigenspace μ k) :
    f.maxGenEigenspaceIndex μ ≤ k := by
  unfold Module.End.maxGenEigenspaceIndex Module.End.maxUnifEigenspaceIndex
    monotonicSequenceLimitIndex
  apply Nat.sInf_le
  intro m hkm
  change f.genEigenspace μ k = f.genEigenspace μ m
  apply le_antisymm
  · exact (f.genEigenspace μ).monotone (by simpa only [Nat.cast_le] using hkm)
  · rw [← he]
    exact f.genEigenspace_le_maximal μ m

/-- **Spectral projectors of a complex square matrix.** Let `A` act by column multiplication.
Index the summands by the distinct roots of its characteristic polynomial. For an eigenvalue
`λ`, its maximal generalized eigenspace is the kernel of `(A - λ I)^l`, where `l` is the
size of the largest Jordan block at `λ`. These subspaces form an internal direct sum, and
`P λ` is the projector onto its summand along the sum of the other summands.

The projectors are the unique family of idempotents with these ranges, pairwise zero products
and sum the identity. In any Jordan basis, `P λ` becomes the diagonal mask for all the
columns in Jordan blocks at `λ`. At a simple eigenvalue one can normalize right and left
eigenvectors so that `w* u = 1`; then `P λ = u w*` for every such normalized pair. The
matrix `(A - λ I) P λ` is nilpotent of index `l`, the least positive exponent killing it.

Source: Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition, SIAM,
2011, §1.8.2, equations (1.16)–(1.19) and the uniqueness remark after (1.18). -/
public theorem spectral_projectors {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    let _ : DecidableEq ℂ := Classical.decEq ℂ
    let ι := A.charpoly.roots.toFinset
    let f : Module.End ℂ (n → ℂ) := Matrix.toLinAlgEquiv' A
    let E : ι → Submodule ℂ (n → ℂ) := fun i ↦ f.maxGenEigenspace (i : ℂ)
    let index : ι → ℕ := fun i ↦ f.maxGenEigenspaceIndex (i : ℂ)
    ∃ h : DirectSum.IsInternal E,
      let P : ι → Matrix n n ℂ := fun i ↦
        Matrix.toLinAlgEquiv'.symm (projector f (fun j : ι ↦ (j : ℂ)) h i)
      (∀ i : ι, E i = f.genEigenspace (i : ℂ) (index i)) ∧
      (∀ i, LinearMap.range (Matrix.toLinAlgEquiv' (P i)) = E i ∧ P i * P i = P i) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧
      (∑ i, P i) = 1 ∧
      (∀ Q : ι → Matrix n n ℂ,
        (∀ i, LinearMap.range (Matrix.toLinAlgEquiv' (Q i)) = E i ∧ Q i * Q i = Q i) →
        (∀ i j, i ≠ j → Q i * Q j = 0) → (∑ i, Q i) = 1 → Q = P) ∧
      (∀ (k : ℕ) (s : Fin k → ℕ) (ρ : Fin k → ℂ) (X : Matrix n n ℂ)
          (e : (Σ j, Fin (s j)) ≃ n),
        (∀ j, 0 < s j) → IsUnit X →
        A = X * Matrix.reindex e e (Matrix.blockDiagonal' (fun j ↦ jordanBlock (s j) (ρ j))) *
          X⁻¹ →
        ∀ i : ι, index i = Finset.univ.sup (fun j ↦ if ρ j = (i : ℂ) then s j else 0) ∧
          P i = X * Matrix.diagonal (fun r ↦ if ρ (e.symm r).1 = (i : ℂ) then 1 else 0) * X⁻¹) ∧
      (∀ i : ι, A.charpoly.roots.count (i : ℂ) = 1 →
        let normalized (u w : n → ℂ) :=
          A.mulVec u = (i : ℂ) • u ∧
            Matrix.vecMul (fun j ↦ star (w j)) A = (i : ℂ) • (fun j ↦ star (w j)) ∧
            dotProduct (fun j ↦ star (w j)) u = 1
        (∃ u w, normalized u w) ∧
          (∀ u w, normalized u w → P i = Matrix.vecMulVec u (fun j ↦ star (w j)))) ∧
      (∀ i : ι, IsLeast {k : ℕ | 0 < k ∧ ((A - (i : ℂ) • 1) * P i) ^ k = 0} (index i))
    := by
  classical
  let ι := A.charpoly.roots.toFinset
  let f : Module.End ℂ (n → ℂ) := Matrix.toLinAlgEquiv' A
  let E : ι → Submodule ℂ (n → ℂ) := fun i ↦ f.maxGenEigenspace (i : ℂ)
  have hchar : f.charpoly = A.charpoly := Matrix.charpoly_toLin' A
  have hroot (i : ι) : f.HasEigenvalue (i : ℂ) := by
    apply (f.hasEigenvalue_iff_isRoot_charpoly (i : ℂ)).mpr
    rw [hchar]
    exact (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp
      (Multiset.mem_toFinset.mp i.property)
  have h : DirectSum.IsInternal E := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (f.independent_maxGenEigenspace.comp Subtype.coe_injective)
    apply top_unique
    rw [← f.iSup_maxGenEigenspace_eq_top]
    apply iSup_le
    intro μ
    by_cases hμ : μ ∈ A.charpoly.roots.toFinset
    · exact le_iSup E ⟨μ, hμ⟩
    · have he : f.maxGenEigenspace μ = ⊥ := by
        by_contra hne
        have hv : f.HasEigenvalue μ :=
          Module.End.HasUnifEigenvalue.lt (by simp) (hne : f.HasUnifEigenvalue μ ⊤)
        have hr := (f.hasEigenvalue_iff_isRoot_charpoly μ).mp hv
        rw [hchar] at hr
        exact hμ (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hr))
      rw [he]
      exact bot_le
  refine ⟨h, ?_⟩
  let P : ι → Matrix n n ℂ := fun i ↦
    Matrix.toLinAlgEquiv'.symm (projector f (fun j : ι ↦ (j : ℂ)) h i)
  have hleast (i : ι) :
      IsLeast {k : ℕ | 0 < k ∧ ((A - (i : ℂ) • 1) * P i) ^ k = 0}
        (f.maxGenEigenspaceIndex (i : ℂ)) := by
    let l := f.maxGenEigenspaceIndex (i : ℂ)
    let g := f - (i : ℂ) • 1
    let p := projector f (fun j : ι ↦ (j : ℂ)) h i
    have hl : 0 < l := by
      apply Nat.pos_of_ne_zero
      intro hz
      have he := f.maxGenEigenspace_eq (i : ℂ)
      change f.maxGenEigenspace (i : ℂ) = f.genEigenspace (i : ℂ) l at he
      rw [hz, Nat.cast_zero, Module.End.genEigenspace_zero] at he
      exact hroot i (le_bot_iff.mp
        ((f.genEigenspace (i : ℂ)).monotone (by simp) |>.trans he.le))
    have hp (k : ℕ) (hk : 0 < k) (x : n → ℂ) :
        ((g * p) ^ k) x = (g ^ k) (p x) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      exact projector_shift_pow f (fun j : ι ↦ (j : ℂ)) h i m x
    have hmap : Matrix.toLinAlgEquiv' ((A - (i : ℂ) • 1) * P i) = g * p := by
      simp only [map_mul, map_sub, map_smul, map_one, P, AlgEquiv.apply_symm_apply]
      rfl
    refine ⟨⟨hl, ?_⟩, ?_⟩
    · apply Matrix.toLinAlgEquiv'.injective
      rw [map_pow, hmap, map_zero]
      apply LinearMap.ext
      intro x
      rw [hp l hl]
      exact (Module.End.mem_genEigenspace_nat.mp
        ((f.maxGenEigenspace_eq (i : ℂ)) ▸
          projector_apply_mem f (fun j : ι ↦ (j : ℂ)) h i x))
    · intro k hk
      apply index_le_of_maxGenEigenspace_eq f (i : ℂ) k
      apply le_antisymm
      · intro x hx
        rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
        have he := congrArg Matrix.toLinAlgEquiv' hk.2
        rw [map_pow, hmap, map_zero] at he
        have hx' := DFunLike.congr_fun he x
        rw [hp k hk.1, projector_eq_self_of_mem f (fun j : ι ↦ (j : ℂ)) h hx] at hx'
        exact hx'
      · exact f.genEigenspace_le_maximal (i : ℂ) k
  change (∀ i : ι, E i = f.genEigenspace (i : ℂ) (f.maxGenEigenspaceIndex (i : ℂ))) ∧ _
  refine ⟨fun i ↦ f.maxGenEigenspace_eq (i : ℂ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    constructor
    · simpa only [P, AlgEquiv.apply_symm_apply] using
        range_projector f (fun j : ι ↦ (j : ℂ)) h i
    · apply Matrix.toLinAlgEquiv'.injective
      simpa only [map_mul, P, AlgEquiv.apply_symm_apply] using
        projector_mul_self f (fun j : ι ↦ (j : ℂ)) h i
  · intro i j hij
    apply Matrix.toLinAlgEquiv'.injective
    simpa only [map_mul, map_zero, P, AlgEquiv.apply_symm_apply] using
      projector_mul_of_ne f (fun j : ι ↦ (j : ℂ)) h hij
  · apply Matrix.toLinAlgEquiv'.injective
    simpa only [map_sum, map_one, P, AlgEquiv.apply_symm_apply] using
      sum_projector f (fun j : ι ↦ (j : ℂ)) h
  · intro Q hr hz _
    have he := eq_projector_of_range_of_mul f (fun j : ι ↦ (j : ℂ)) h
      (fun i ↦ Matrix.toLinAlgEquiv' (Q i)) (fun i ↦ (hr i).1)
      (fun i ↦ by simpa only [map_mul] using congrArg Matrix.toLinAlgEquiv' (hr i).2)
      (fun i j hij ↦ by
        simpa only [map_mul, map_zero] using congrArg Matrix.toLinAlgEquiv' (hz i j hij))
    funext i
    apply Matrix.toLinAlgEquiv'.injective
    simpa only [P, AlgEquiv.apply_symm_apply] using congrFun he i
  · intro k s ρ X e hs hX hA i
    let J := Matrix.reindex e e (Matrix.blockDiagonal' (fun j ↦ jordanBlock (s j) (ρ j)))
    let b : (Σ j, Fin (s j)) → n → ℂ := fun q ↦ X.mulVec (Pi.single (e q) 1)
    have hXdet := (Matrix.isUnit_iff_isUnit_det X).mp hX
    have hAX : A * X = X * J := by
      change A = X * J * X⁻¹ at hA
      rw [hA, Matrix.mul_assoc, Matrix.nonsing_inv_mul X hXdet, mul_one]
    have hbne (q : Σ j, Fin (s j)) : b q ≠ 0 := by
      intro hz
      have he := congrArg (fun v : n → ℂ ↦ X⁻¹.mulVec v) hz
      change X⁻¹.mulVec (X.mulVec (Pi.single (e q) 1)) = X⁻¹.mulVec 0 at he
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul X hXdet,
        Matrix.one_mulVec, Matrix.mulVec_zero] at he
      have ht := congrFun he (e q)
      simp at ht
    have hshift (j : Fin k) (r : Fin (s j)) :
        (f - ρ j • 1) (b ⟨j, r⟩) =
          if hr : 0 < r.val then b ⟨j, ⟨r.val - 1, by omega⟩⟩ else 0 := by
      let y : n → ℂ := Pi.single (e ⟨j, r⟩) 1
      have ht : (f - ρ j • 1) (b ⟨j, r⟩) = X.mulVec ((J - ρ j • 1).mulVec y) := by
        change A.mulVec (X.mulVec y) - ρ j • X.mulVec y = _
        rw [Matrix.mulVec_mulVec, hAX, ← Matrix.mulVec_mulVec]
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_sub, Matrix.mulVec_smul]
      rw [ht, reindex_jordan_shift_single k s ρ e j r]
      by_cases hr : 0 < r.val
      · simp only [dite_eq_left hr]
        rfl
      · simp only [dite_eq_right hr, Matrix.mulVec_zero]
    have hbpow (j : Fin k) (r : Fin (s j)) (m : ℕ) :
        ((f - ρ j • 1) ^ m) (b ⟨j, r⟩) =
          if hm : m ≤ r.val then b ⟨j, ⟨r.val - m, by omega⟩⟩ else 0 := by
      apply chain_power (f - ρ j • 1) (s j) (fun r ↦ b ⟨j, r⟩)
      · intro r hr
        rw [hshift, dite_eq_right (by simpa only [hr] using (by decide : ¬ 0 < 0))]
      · intro r hr
        rw [hshift, dite_eq_left hr]
    have hbmem (j : Fin k) (r : Fin (s j)) : b ⟨j, r⟩ ∈ f.maxGenEigenspace (ρ j) := by
      rw [f.mem_maxGenEigenspace]
      exact ⟨r.val + 1, by rw [hbpow, dite_eq_right (by omega)]⟩
    have hρ (j : Fin k) : ρ j ∈ A.charpoly.roots.toFinset := by
      let r : Fin (s j) := ⟨0, hs j⟩
      have he : f.maxGenEigenspace (ρ j) ≠ ⊥ := by
        intro hz
        have hm := hbmem j r
        rw [hz] at hm
        exact hbne ⟨j, r⟩ hm
      have hv : f.HasEigenvalue (ρ j) :=
        Module.End.HasUnifEigenvalue.lt (by simp) (he : f.HasUnifEigenvalue (ρ j) ⊤)
      have hr := (f.hasEigenvalue_iff_isRoot_charpoly (ρ j)).mp hv
      rw [hchar] at hr
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hr)
    have hPi : Matrix.toLinAlgEquiv' (P i) =
        projector f (fun j : ι ↦ (j : ℂ)) h i := AlgEquiv.apply_symm_apply _ _
    have hPb (j : Fin k) (r : Fin (s j)) :
        (P i).mulVec (b ⟨j, r⟩) = if ρ j = (i : ℂ) then b ⟨j, r⟩ else 0 := by
      change Matrix.toLinAlgEquiv' (P i) (b ⟨j, r⟩) = _
      rw [hPi]
      by_cases hj : ρ j = (i : ℂ)
      · rw [ite_eq_left hj]
        apply projector_eq_self_of_mem f (fun j : ι ↦ (j : ℂ)) h
        rw [← hj]
        exact hbmem j r
      · rw [ite_eq_right hj]
        exact projector_eq_zero_of_mem f (fun j : ι ↦ (j : ℂ)) h
          (i := i) (j := ⟨ρ j, hρ j⟩)
          (fun he ↦ hj (congrArg Subtype.val he)) (hbmem j r)
    have hPX : P i * X = X * Matrix.diagonal
        (fun r ↦ if ρ (e.symm r).1 = (i : ℂ) then 1 else 0) := by
      ext t u
      obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective u
      have he := congrFun (hPb j r) t
      dsimp only [b] at he
      rw [Matrix.mulVec_mulVec] at he
      by_cases hj : ρ j = (i : ℂ)
      · simpa [Matrix.mulVec_single_one, Matrix.col_apply,
          Matrix.mul_diagonal, hj] using he
      · simpa [Matrix.mulVec_single_one, Matrix.col_apply,
          Matrix.mul_diagonal, hj] using he
    have hmask : P i = X * Matrix.diagonal
        (fun r ↦ if ρ (e.symm r).1 = (i : ℂ) then 1 else 0) * X⁻¹ := by
      calc
        P i = P i * X * X⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv X hXdet, mul_one]
        _ = _ := congrArg (fun M ↦ M * X⁻¹) hPX
    let L := Finset.univ.sup (fun j ↦ if ρ j = (i : ℂ) then s j else 0)
    have hLs (j : Fin k) (hj : ρ j = (i : ℂ)) : s j ≤ L := by
      have he := Finset.le_sup (f := fun j ↦ if ρ j = (i : ℂ) then s j else 0)
        (Finset.mem_univ j)
      simpa only [ite_eq_left hj] using he
    have hLpos : 0 < L := by
      by_contra hnot
      have hLzero : L = 0 := Nat.eq_zero_of_not_pos hnot
      have hnomatch (j : Fin k) : ρ j ≠ (i : ℂ) := by
        intro hj
        have he := hLs j hj
        rw [hLzero] at he
        exact Nat.not_le_of_gt (hs j) he
      have hm : Matrix.diagonal
          (fun r ↦ if ρ (e.symm r).1 = (i : ℂ) then (1 : ℂ) else 0) = 0 := by
        ext r t
        simp [Matrix.diagonal, hnomatch]
      have hpzero : P i = 0 := by rw [hmask, hm, mul_zero, zero_mul]
      obtain ⟨u, hu⟩ := (hroot i).exists_hasEigenvector
      have hfix : (P i).mulVec u = u := by
        change Matrix.toLinAlgEquiv' (P i) u = u
        rw [hPi]
        exact projector_eq_self_of_mem f (fun j : ι ↦ (j : ℂ)) h
          (f.genEigenspace_le_maximal (i : ℂ) 1 hu.1)
      rw [hpzero, Matrix.zero_mulVec] at hfix
      exact hu.2 hfix.symm
    let g := f - (i : ℂ) • 1
    let p := projector f (fun j : ι ↦ (j : ℂ)) h i
    let D := (A - (i : ℂ) • 1) * P i
    have hD : Matrix.toLinAlgEquiv' D = g * p := by
      simp only [D, map_mul, map_sub, map_smul, map_one, hPi]
      rfl
    have hpw (m : ℕ) (hm : 0 < m) (q : Σ j, Fin (s j)) :
        ((g * p) ^ m) (b q) = (g ^ m) (p (b q)) := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
      exact projector_shift_pow f (fun j : ι ↦ (j : ℂ)) h i l (b q)
    have hpb (j : Fin k) (r : Fin (s j)) :
        p (b ⟨j, r⟩) = if ρ j = (i : ℂ) then b ⟨j, r⟩ else 0 := by
      have he := hPb j r
      change Matrix.toLinAlgEquiv' (P i) (b ⟨j, r⟩) = _ at he
      rw [hPi] at he
      exact he
    have hzero : D ^ L = 0 := by
      have hZX : D ^ L * X = 0 := by
        apply Matrix.ext_of_mulVec_single
        intro u
        obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective u
        rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
        change Matrix.toLinAlgEquiv' (D ^ L) (b ⟨j, r⟩) = 0
        rw [map_pow, hD, hpw L hLpos, hpb]
        by_cases hj : ρ j = (i : ℂ)
        · rw [ite_eq_left hj]
          change ((f - (i : ℂ) • 1) ^ L) (b ⟨j, r⟩) = 0
          rw [← hj, hbpow, dite_eq_right (by have he := hLs j hj; omega)]
        · rw [ite_eq_right hj, map_zero]
      calc
        D ^ L = D ^ L * X * X⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv X hXdet, mul_one]
        _ = 0 := by rw [hZX, zero_mul]
    refine ⟨?_, hmask⟩
    change f.maxGenEigenspaceIndex (i : ℂ) = L
    apply le_antisymm
    · exact (hleast i).2 ⟨hLpos, hzero⟩
    · apply Finset.sup_le
      intro j _
      by_cases hj : ρ j = (i : ℂ)
      · rw [ite_eq_left hj]
        by_contra hnot
        have hlt : f.maxGenEigenspaceIndex (i : ℂ) < s j := Nat.lt_of_not_ge hnot
        let r : Fin (s j) := ⟨s j - 1, by have he := hs j; omega⟩
        have he := DFunLike.congr_fun
          (congrArg Matrix.toLinAlgEquiv' (hleast i).1.2) (b ⟨j, r⟩)
        simp only [map_zero, LinearMap.zero_apply] at he
        change Matrix.toLinAlgEquiv' (D ^ f.maxGenEigenspaceIndex (i : ℂ)) (b ⟨j, r⟩) = 0 at he
        rw [map_pow, hD, hpw _ (hleast i).1.1, hpb, ite_eq_left hj] at he
        change ((f - (i : ℂ) • 1) ^ f.maxGenEigenspaceIndex (i : ℂ)) (b ⟨j, r⟩) = 0 at he
        rw [← hj, hbpow, dite_eq_left (by
          change f.maxGenEigenspaceIndex (ρ j) ≤ s j - 1
          rw [hj]
          omega)] at he
        exact hbne _ he
      · rw [ite_eq_right hj]
        exact Nat.zero_le _
  · intro i hi
    have hdim : Module.finrank ℂ (E i) = 1 := by
      rw [LinearMap.finrank_maxGenEigenspace_eq, hchar, ← Polynomial.count_roots]
      exact hi
    have formula (u w : n → ℂ)
        (hu : A.mulVec u = (i : ℂ) • u)
        (hw : Matrix.vecMul (fun j ↦ star (w j)) A = (i : ℂ) • (fun j ↦ star (w j)))
        (hn : dotProduct (fun j ↦ star (w j)) u = 1) :
        P i = Matrix.vecMulVec u (fun j ↦ star (w j)) := by
      have hu0 : u ≠ 0 := by
        intro hz
        simp only [hz, dotProduct_zero, zero_ne_one] at hn
      have huE : u ∈ E i := f.genEigenspace_le_maximal (i : ℂ) 1
        (Module.End.mem_genEigenspace_one.mpr hu)
      have hspan : f.maxGenEigenspace (i : ℂ) = ℂ ∙ u :=
        eq_span_singleton_of_mem_of_finrank_eq_one hdim huE hu0
      apply Matrix.toLinAlgEquiv'.injective
      simp only [P, AlgEquiv.apply_symm_apply]
      let _ : DirectSum.Decomposition E := h.chooseDecomposition
      apply DirectSum.decompose_lhom_ext E
      intro j
      apply LinearMap.ext
      intro x
      change projector f (fun j : ι ↦ (j : ℂ)) h i (x : n → ℂ) =
        (Matrix.vecMulVec u (fun j ↦ star (w j))).mulVec (x : n → ℂ)
      by_cases hij : i = j
      · subst j
        rw [projector_eq_self_of_mem f (fun j : ι ↦ (j : ℂ)) h x.property]
        have hx : (x : n → ℂ) ∈ f.maxGenEigenspace (i : ℂ) := x.property
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hx)
        rw [← hc, Matrix.vecMulVec_mulVec, dotProduct_smul, hn]
        simp
      · rw [projector_eq_zero_of_mem f (fun j : ι ↦ (j : ℂ)) h (fun hji ↦ hij hji.symm) x.property]
        obtain ⟨k, hk⟩ := (f.mem_maxGenEigenspace (j : ℂ) (x : n → ℂ)).mp x.property
        have hd := left_dot_pow A (fun j ↦ star (w j)) (i : ℂ) (j : ℂ) hw k (x : n → ℂ)
        change dotProduct (fun j ↦ star (w j)) (((f - (j : ℂ) • 1) ^ k) (x : n → ℂ)) = _ at hd
        rw [hk, dotProduct_zero] at hd
        have hδ : (i : ℂ) - (j : ℂ) ≠ 0 := sub_ne_zero.mpr
          (fun he ↦ hij (Subtype.ext he))
        have hz := (mul_eq_zero.mp hd.symm).resolve_left (pow_ne_zero k hδ)
        rw [Matrix.vecMulVec_mulVec, hz]
        simp
    refine ⟨?_, fun u w hn ↦ formula u w hn.1 hn.2.1 hn.2.2⟩
    obtain ⟨u, hu⟩ := (hroot i).exists_hasEigenvector
    have huE : u ∈ E i := f.genEigenspace_le_maximal (i : ℂ) 1 hu.1
    have hspan : f.maxGenEigenspace (i : ℂ) = ℂ ∙ u :=
      eq_span_singleton_of_mem_of_finrank_eq_one hdim huE hu.2
    obtain ⟨r, hr⟩ : ∃ r, u r ≠ 0 := by
      by_contra h
      apply hu.2
      ext r
      exact not_not.mp ((not_exists.mp h) r)
    let v : n → ℂ := fun j ↦ P i r j / u r
    have hPi : Matrix.toLinAlgEquiv' (P i) =
        projector f (fun j : ι ↦ (j : ℂ)) h i := AlgEquiv.apply_symm_apply _ _
    have houter : P i = Matrix.vecMulVec u v := by
      ext a b
      have hx := projector_apply_mem f (fun j : ι ↦ (j : ℂ)) h i (Pi.single b 1)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hx)
      have hc' : c • u = (P i).mulVec (Pi.single b 1) := by
        change c • u = Matrix.toLinAlgEquiv' (P i) (Pi.single b 1)
        rw [hPi]
        exact hc
      have hb (a : n) : c * u a = P i a b := by
        simpa using congrFun hc' a
      change P i a b = u a * (P i r b / u r)
      rw [← hb a, ← hb r, mul_div_cancel_right₀ c hr, mul_comm]
    have hnorm : dotProduct v u = 1 := by
      have hp := projector_eq_self_of_mem f (fun j : ι ↦ (j : ℂ)) h huE
      have hp' : (P i).mulVec u = u := by
        change Matrix.toLinAlgEquiv' (P i) u = u
        rw [hPi]
        exact hp
      rw [houter, Matrix.vecMulVec_mulVec] at hp'
      have he := congrFun hp' r
      change u r * dotProduct v u = u r at he
      exact mul_left_cancel₀ hr (he.trans (mul_one (u r)).symm)
    have hfu : f u = (i : ℂ) • u := hu.apply_eq_smul
    have hfP : f * projector f (fun j : ι ↦ (j : ℂ)) h i =
        (i : ℂ) • projector f (fun j : ι ↦ (j : ℂ)) h i := by
      apply LinearMap.ext
      intro x
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (hspan ▸ projector_apply_mem f (fun j : ι ↦ (j : ℂ)) h i x)
      change f (projector f (fun j : ι ↦ (j : ℂ)) h i x) =
        (i : ℂ) • projector f (fun j : ι ↦ (j : ℂ)) h i x
      rw [← hc, map_smul, hfu, smul_comm]
    have hPA : P i * A = (i : ℂ) • P i := by
      apply Matrix.toLinAlgEquiv'.injective
      simp only [map_mul, map_smul, P, AlgEquiv.apply_symm_apply]
      exact (commute_projector f (fun j : ι ↦ (j : ℂ)) h i).eq.symm.trans hfP
    have hv : Matrix.vecMul v A = (i : ℂ) • v := by
      rw [houter, Matrix.vecMulVec_mul, ← Matrix.vecMulVec_smul] at hPA
      funext j
      have he := congrFun (congrFun hPA r) j
      exact mul_left_cancel₀ hr he
    refine ⟨u, fun j ↦ star (v j), hu.apply_eq_smul, ?_, ?_⟩
    · simpa only [star_star] using hv
    · simpa only [star_star] using hnorm
  · exact hleast
/-- **Spectral decomposition of a complex square matrix.** Let `A` act by column
multiplication on the complex vectors indexed by a finite type. Index the summands by the
distinct roots `λᵢ` of the characteristic polynomial of `A`. The maximal generalized
eigenspaces form an internal direct sum, and `Pᵢ` is the projector onto the summand at
`λᵢ` along all the other summands. Put `Dᵢ = (A - λᵢ I) Pᵢ`. Its least positive nilpotency
exponent is `maxGenEigenspaceIndex` for `A` acting by column multiplication at `λᵢ`: the
kernel-stabilisation index at which the kernels of powers of `A - λᵢ I` reach the maximal
generalized eigenspace. Then `A = ∑ᵢ (λᵢ Pᵢ + Dᵢ)`.
Both `Pᵢ Dⱼ` and `Dⱼ Pᵢ` equal `Dᵢ` when `i = j` and are zero otherwise.
Also `A Pᵢ = Pᵢ A = λᵢ Pᵢ + Dᵢ`, and for every natural number `k` (including zero),
`Aᵏ Pᵢ = Pᵢ Aᵏ = (λᵢ I + Dᵢ)ᵏ Pᵢ`.

Given a Jordan presentation, the Jordan-basis clause of `spectral_projectors` identifies
that kernel-stabilisation index with the size of the largest Jordan block at `λᵢ`.

Source: Yousef Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition,
SIAM, 2011, §1.8.2, Theorem 1.3 and equations (1.21)–(1.23), pp. 17–18. In (1.21) the book
prints `δᵢⱼ Pᵢ`; the correct right-hand side is `δᵢⱼ Dᵢ`.
https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf -/
public theorem spectral_decomposition {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    let _ : DecidableEq ℂ := Classical.decEq ℂ
    let ι := A.charpoly.roots.toFinset
    let f : Module.End ℂ (n → ℂ) := Matrix.toLinAlgEquiv' A
    ∃ h : DirectSum.IsInternal (fun i : ι ↦ f.maxGenEigenspace (i : ℂ)),
      let P : ι → Matrix n n ℂ := fun i ↦
        Matrix.toLinAlgEquiv'.symm (projector f (fun j : ι ↦ (j : ℂ)) h i)
      let D : ι → Matrix n n ℂ := fun i ↦ (A - (i : ℂ) • 1) * P i
      (∀ i : ι, IsLeast {l : ℕ | 0 < l ∧ D i ^ l = 0} (f.maxGenEigenspaceIndex (i : ℂ))) ∧
      A = (∑ i, ((i : ℂ) • P i + D i)) ∧
      (∀ i j, P i * D j = (if i = j then D i else 0) ∧
        D j * P i = (if i = j then D i else 0)) ∧
      (∀ i, A * P i = P i * A ∧ A * P i = (i : ℂ) • P i + D i) ∧
      ∀ i (k : ℕ), A ^ k * P i = P i * A ^ k ∧
        A ^ k * P i = ((i : ℂ) • 1 + D i) ^ k * P i := by
  classical
  let ι := A.charpoly.roots.toFinset
  let f : Module.End ℂ (n → ℂ) := Matrix.toLinAlgEquiv' A
  obtain ⟨h, _, hrange, horth, hsum, _, _, _, hnil⟩ := spectral_projectors A
  refine ⟨h, ?_⟩
  let P : ι → Matrix n n ℂ := fun i ↦
    Matrix.toLinAlgEquiv'.symm (projector f (fun j : ι ↦ (j : ℂ)) h i)
  let D : ι → Matrix n n ℂ := fun i ↦ (A - (i : ℂ) • 1) * P i
  have hsumP : (∑ i, P i) = 1 := hsum
  have hid (i : ι) : P i * P i = P i := (hrange i).2
  have hzero (i j : ι) (hij : i ≠ j) : P i * P j = 0 := horth i j hij
  have hc (i : ι) : Commute A (P i) := by
    change A * P i = P i * A
    apply Matrix.toLinAlgEquiv'.injective
    simpa only [map_mul, P, AlgEquiv.apply_symm_apply] using
      (commute_projector f (fun j : ι ↦ (j : ℂ)) h i).eq
  have hAP (i : ι) : A * P i = (i : ℂ) • P i + D i := by
    simp only [D, sub_mul, smul_mul_assoc, one_mul]
    abel
  have hcross (i j : ι) : P i * D j = (if i = j then D i else 0) ∧
      D j * P i = (if i = j then D i else 0) := by
    have hshift : P i * (A - (j : ℂ) • 1) = (A - (j : ℂ) • 1) * P i := by
      simp only [mul_sub, sub_mul, ← (hc i).eq, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    have hl : P i * D j = (A - (j : ℂ) • 1) * (P i * P j) := by
      dsimp only [D]
      rw [← mul_assoc, hshift, mul_assoc]
    have hr : D j * P i = (A - (j : ℂ) • 1) * (P j * P i) := mul_assoc _ _ _
    by_cases hij : i = j
    · subst j
      simpa only [if_pos rfl, hid i] using And.intro hl hr
    · simpa only [if_neg hij, hzero i j hij, hzero j i hij.symm, mul_zero] using And.intro hl hr
  change (∀ i : ι, IsLeast {l : ℕ | 0 < l ∧ D i ^ l = 0} (f.maxGenEigenspaceIndex (i : ℂ))) ∧
    A = (∑ i, ((i : ℂ) • P i + D i)) ∧
    (∀ i j, P i * D j = (if i = j then D i else 0) ∧
      D j * P i = (if i = j then D i else 0)) ∧
    (∀ i, A * P i = P i * A ∧ A * P i = (i : ℂ) • P i + D i) ∧
    ∀ i (k : ℕ), A ^ k * P i = P i * A ^ k ∧
      A ^ k * P i = ((i : ℂ) • 1 + D i) ^ k * P i
  refine ⟨hnil, ?_, hcross, fun i ↦ ⟨(hc i).eq, hAP i⟩, ?_⟩
  · calc
      A = A * (∑ i, P i) := by rw [hsumP, mul_one]
      _ = ∑ i, ((i : ℂ) • P i + D i) := by simp only [Finset.mul_sum, hAP]
  · intro i k
    refine ⟨((hc i).pow_left k).eq, ?_⟩
    let B : Matrix n n ℂ := (i : ℂ) • 1 + D i
    have hleft : P i * B = (i : ℂ) • P i + D i := by
      simp only [B, mul_add, mul_smul_comm, mul_one, (hcross i i).1, if_pos rfl]
    have hright : B * P i = (i : ℂ) • P i + D i := by
      simp only [B, add_mul, smul_mul_assoc, one_mul, (hcross i i).2, if_pos rfl]
    have hAB : A * P i = P i * B := (hAP i).trans hleft.symm
    have hPB : P i * B = B * P i := hleft.trans hright.symm
    change A ^ k * P i = B ^ k * P i
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        A ^ (k + 1) * P i = A ^ k * (A * P i) := by rw [pow_succ, mul_assoc]
        _ = (A ^ k * P i) * B := by rw [hAB, mul_assoc]
        _ = (B ^ k * P i) * B := by rw [ih]
        _ = B ^ (k + 1) * P i := by rw [mul_assoc, hPB, ← mul_assoc, pow_succ]

end MathlibExt.Analysis.SpectralProjectors
