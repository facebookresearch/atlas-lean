/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Eigenvalue survival under a rank-one update

A rank-one update may remove an eigenvalue whose eigenspace is one-dimensional, even if that
eigenvalue is repeated in the characteristic polynomial. The two obstructions to removal are
exactly the vanishing of the update row on a right eigenvector and the vanishing of a left
eigenvector on the update column.
-/

open Module.End

namespace Matrix

variable {K ι : Type*} [Field K] [Fintype ι]

private lemma multiple_of_eigenvector (A : Matrix ι ι K) (r : K) (u w : ι → K)
    (hd : Module.finrank K (eigenspace A.mulVecLin r) = 1) (hu : u ≠ 0)
    (heu : A *ᵥ u = r • u) (hew : A *ᵥ w = r • w) : ∃ c : K, c • u = w := by
  let u' : eigenspace A.mulVecLin r := ⟨u, mem_eigenspace_iff.mpr heu⟩
  let w' : eigenspace A.mulVecLin r := ⟨w, mem_eigenspace_iff.mpr hew⟩
  have nz : u' ≠ 0 := fun e ↦ hu (congrArg Subtype.val e)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' u' nz).mp hd w'
  exact ⟨c, congrArg Subtype.val hc⟩

private lemma persistence_necessary (A : Matrix ι ι K) (r : K) (u v x y w : ι → K)
    (hd : Module.finrank K (eigenspace A.mulVecLin r) = 1) (hu : u ≠ 0)
    (heu : A *ᵥ u = r • u) (hev : v ᵥ* A = r • v) (hw : w ≠ 0)
    (he : (A + vecMulVec x y) *ᵥ w = r • w) : y ⬝ᵥ u = 0 ∨ v ⬝ᵥ x = 0 := by
  -- Pair the updated eigenvector equation with the old left eigenvector.
  by_cases hx : v ⬝ᵥ x = 0
  · exact Or.inr hx
  apply Or.inl
  rw [add_mulVec, vecMulVec_mulVec, op_smul_eq_smul] at he
  have paired := congrArg (fun z ↦ v ⬝ᵥ z) he
  simp only [dotProduct_add, dotProduct_mulVec, hev, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, add_eq_left] at paired
  have hyw : y ⬝ᵥ w = 0 := (mul_eq_zero.mp paired).resolve_right hx
  rw [hyw, zero_smul, add_zero] at he
  obtain ⟨c, hc⟩ := multiple_of_eigenvector A r u w hd hu heu he
  have hc0 : c ≠ 0 := by rintro rfl; exact hw (by simpa using hc.symm)
  rw [← hc, dotProduct_smul, smul_eq_mul] at hyw
  exact (mul_eq_zero.mp hyw).resolve_left hc0

variable [DecidableEq ι]

/- A spectral value has a nonzero right eigenvector, and conversely. -/
private theorem mem_spec_iff_exists_right (S : Matrix ι ι K) (μ : K) :
    μ ∈ spectrum K S ↔ ∃ w : ι → K, w ≠ 0 ∧ S *ᵥ w = μ • w := by
  rw [← S.spectrum_toLin', ← hasEigenvalue_iff_mem_spectrum, hasEigenvalue_iff,
    Submodule.ne_bot_iff]
  simp only [mem_eigenspace_iff, Matrix.toLin'_apply, and_comm]

/- A nonzero left eigenvector witnesses membership in the matrix spectrum. -/
private theorem mem_spec_of_left {S : Matrix ι ι K} {μ : K} {v : ι → K}
    (hv : v ≠ 0) (h : v ᵥ* S = μ • v) : μ ∈ spectrum K S := by
  rw [← S.spectrum_transpose, mem_spec_iff_exists_right]
  exact ⟨v, hv, (mulVec_transpose S v).trans h⟩

/-- **Survival of an eigenvalue of geometric multiplicity one under a rank-one update.**

Let $A$ be a square matrix over a field $K$, and let $r\in K$ have a one-dimensional eigenspace.
Take nonzero right and left eigenvectors $u$ and $v^{\mathsf T}$ at $r$. For vectors $x,y$ over
$K$, the scalar $r$ belongs to the spectrum of $A+xy^{\mathsf T}$ if and only if
$y^{\mathsf T}u=0$ or $v^{\mathsf T}x=0$. The pairings are bilinear; there is no conjugation,
algebraic simplicity assumption, or normalization of $v^{\mathsf T}u$.

Source: K. Castillo and I. Zaballa, *On a formula of Thompson and McEnteggert for the
adjugate matrix*, Linear Algebra and its Applications 634 (2022), 37–56
([DOI](https://doi.org/10.1016/j.laa.2021.10.021)), read in
[arXiv:2103.13739v1, §3, Prop. 3.3, p. 14](https://arxiv.org/pdf/2103.13739v1#page=14).
The authors return to an arbitrary field at the end of p. 13. The proof here uses only the
one-dimensional eigenspace and the two eigenvector equations. -/
public theorem mem_spectrum_add_vecMulVec_iff (A : Matrix ι ι K) (r : K) (u v x y : ι → K)
    (hd : Module.finrank K (eigenspace A.mulVecLin r) = 1)
    (hu : u ≠ 0) (heu : A *ᵥ u = r • u) (hv : v ≠ 0) (hev : v ᵥ* A = r • v) :
    r ∈ spectrum K (A + vecMulVec x y) ↔ y ⬝ᵥ u = 0 ∨ v ⬝ᵥ x = 0 := by
  constructor
  · intro h
    obtain ⟨w, hw, hew⟩ := (mem_spec_iff_exists_right _ _).mp h
    exact persistence_necessary A r u v x y w hd hu heu hev hw hew
  · rintro (hy | hx)
    · refine (mem_spec_iff_exists_right _ _).mpr ⟨u, hu, ?_⟩
      simp [add_mulVec, vecMulVec_mulVec, hy, heu]
    · apply mem_spec_of_left hv
      simp [vecMul_add, vecMul_vecMulVec, hx, hev]

/-- **Rank-one eigenvalue survival over an extension of the coefficient field.**

Let $A,x,y$ be defined over a field $K$, and let $r$ lie in a field extension $E/K$. Assume
that $r$ has a one-dimensional eigenspace for $A$ over $E$, with nonzero right and left
eigenvectors $u,v^{\mathsf T}$ over $E$. Then the characteristic polynomial of $A+xy^{\mathsf T}$
vanishes at $r$ precisely when $y^{\mathsf T}u=0$ or $v^{\mathsf T}x=0$ in $E$.

Source: K. Castillo and I. Zaballa, *On a formula of Thompson and McEnteggert for the
adjugate matrix*, Linear Algebra and its Applications 634 (2022), 37–56
([DOI](https://doi.org/10.1016/j.laa.2021.10.021)), read in
[arXiv:2103.13739v1, §3, Prop. 3.3, p. 14](https://arxiv.org/pdf/2103.13739v1#page=14).
The source permits the eigenvalue to lie in an extension. Here the update is mapped entrywise
to that extension and the criterion is applied there. -/
public theorem aeval_charpoly_add_vecMulVec_eq_zero_iff {E : Type*} [Field E] [Algebra K E]
    (A : Matrix ι ι K) (r : E) (u v : ι → E) (x y : ι → K)
    (hd : Module.finrank E (eigenspace (A.map (algebraMap K E)).mulVecLin r) = 1)
    (hu : u ≠ 0) (heu : A.map (algebraMap K E) *ᵥ u = r • u)
    (hv : v ≠ 0) (hev : v ᵥ* A.map (algebraMap K E) = r • v) :
    Polynomial.aeval r (A + vecMulVec x y).charpoly = 0 ↔
      (algebraMap K E ∘ y) ⬝ᵥ u = 0 ∨ v ⬝ᵥ (algebraMap K E ∘ x) = 0 := by
  let f := algebraMap K E
  have hmap : (A + vecMulVec x y).map f = A.map f + vecMulVec (f ∘ x) (f ∘ y) := by
    ext i j
    simp [vecMulVec_apply, f]
  have h := mem_spectrum_add_vecMulVec_iff (A.map f) r u v (f ∘ x) (f ∘ y) hd hu heu hv hev
  rwa [mem_spectrum_iff_isRoot_charpoly, ← hmap, charpoly_map, Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap] at h

end Matrix
