/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import MathlibExt.Analysis.CStarAlgebra.SeminormCompletion
import MathlibExt.Analysis.CStarAlgebra.SeminormPullback
import MathlibExt.Analysis.CStarAlgebra.SeminormUnitary

/-!
# The full C*-algebra of a discrete group

On the complex group algebra the involution conjugates coefficients and inverts group
words. Every C*-seminorm is bounded on each word by one, hence uniformly bounded on each
finite linear combination. The full group C*-algebra completes the supremum of **all**
these seminorms, not the seminorm of a selected representation.
-/

@[expose] public section

noncomputable section

namespace FullGroupCStarAlgebra

open MonoidAlgebra

variable {G : Type*} [Group G]

/-- For a discrete group `G`, the additive adjoint on `ℂ[G]` conjugates each coefficient
and reindexes its finite support by inversion in `G`.

Sources: Brown and Ozawa, *C*-Algebras and Finite-Dimensional Approximations*, §2.5. -/
def adjoint : MonoidAlgebra ℂ G ≃+ MonoidAlgebra ℂ G :=
  (mapAddEquiv G (starAddEquiv : ℂ ≃+ ℂ)).trans (mapDomainAddEquiv ℂ (Equiv.inv G))

private lemma adjoint_single (g : G) (z : ℂ) :
    adjoint (single g z) = single g⁻¹ (star z) := by
  simp [adjoint]

/-- On the complex group algebra of a discrete group `G`, the involution sends each term
`z δ_g` to `conj(z) δ_{g⁻¹}` and extends additively.

Sources: N. P. Brown and N. Ozawa, *C*-Algebras and Finite-Dimensional Approximations*, §2.5. -/
scoped instance groupRingStar : StarRing (MonoidAlgebra ℂ G) where
  star := adjoint
  star_involutive x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | single g z => simp only [adjoint_single, inv_inv, star_star]
  star_add := adjoint.map_add
  star_mul x y := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp only [add_mul, map_add, mul_add, hx, hy]
    | single g z =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ hx hy => simp only [mul_add, map_add, add_mul, hx, hy]
      | single h w => simp only [single_mul_single, adjoint_single, mul_inv_rev, star_mul]

/-- For a discrete group `G`, `g ∈ G` and `z ∈ ℂ`, the adjoint of `z δ_g` in `ℂ[G]`
is `conj(z) δ_{g⁻¹}`.

Sources: Brown and Ozawa, *C*-Algebras and Finite-Dimensional Approximations*, §2.5. -/
@[simp] theorem star_single (g : G) (z : ℂ) :
    star (single g z) = single g⁻¹ (star z) := adjoint_single g z

/-- The group-ring involution on `ℂ[G]` for a discrete group `G` is conjugate-linear:
`(c x)* = conj(c) x*` for every complex scalar `c` and finite group-ring sum `x`.

Sources: Brown and Ozawa, *C*-Algebras and Finite-Dimensional Approximations*, §2.5. -/
scoped instance groupRingStarModule : StarModule ℂ (MonoidAlgebra ℂ G) where
  star_smul c x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp only [smul_add, star_add, hx, hy]
    | single g z => simp only [MonoidAlgebra.smul_single, star_single, star_smul]

private theorem single_le (p : CStarSeminorm (MonoidAlgebra ℂ G)) (g : G) (z : ℂ) :
    p (single g z) ≤ ‖z‖ := by
  have hu : single g (1 : ℂ) ∈ unitary (MonoidAlgebra ℂ G) := by
    simp [Unitary.mem_iff, MonoidAlgebra.one_def]
  calc
    p (single g z) = p (z • single g (1 : ℂ)) := by simp [MonoidAlgebra.smul_single]
    _ = ‖z‖ * p (single g 1) := map_smul_eq_mul p z _
    _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left (p.map_unitary_le ⟨_, hu⟩) (norm_nonneg _)
    _ = ‖z‖ := mul_one _

private theorem pointwiseBound (x : MonoidAlgebra ℂ G) :
    ∃ C : ℝ, ∀ p : CStarSeminorm (MonoidAlgebra ℂ G), p x ≤ C := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, fun p => (map_zero p).le⟩
  | add x y hx hy =>
    obtain ⟨C, hC⟩ := hx
    obtain ⟨D, hD⟩ := hy
    exact ⟨C + D, fun p => (map_add_le_add p _ _).trans (add_le_add (hC p) (hD p))⟩
  | single g z => exact ⟨‖z‖, fun p => single_le p g z⟩

/-- Every fixed element `x` of the complex group ring of a discrete group `G` has uniformly
bounded `p(x)` over all C*-seminorms `p` with the group involution.

Sources: Derived here from the bound on group unitaries in Brown and Ozawa,
*C*-Algebras and Finite-Dimensional Approximations*, §2.5. -/
theorem bddAbove_seminormValues (x : MonoidAlgebra ℂ G) :
    BddAbove ((fun p : CStarSeminorm (MonoidAlgebra ℂ G) => p x) '' Set.univ) := by
  obtain ⟨C, hC⟩ := pointwiseBound x
  exact ⟨C, fun _ ⟨p, _, hp⟩ => hp ▸ hC p⟩

/-- For a discrete group `G`, the full C*-seminorm of `x ∈ ℂ[G]` is the pointwise supremum
of `p(x)` over all C*-seminorms `p` on the complex group algebra with its group involution.

Sources: Brown and Ozawa, *C*-Algebras and Finite-Dimensional Approximations*, §2.5. -/
def fullSeminorm (G : Type*) [Group G] : CStarSeminorm (MonoidAlgebra ℂ G) :=
  CStarSeminorm.sSup Set.univ Set.univ_nonempty bddAbove_seminormValues

/-- On the complex group ring of a discrete group `G`, every C*-seminorm `p` is bounded
pointwise by the full seminorm, including on sums of distinct group words.

Sources: Brown and Ozawa, *C*-Algebras and Finite-Dimensional Approximations*, §2.5. -/
theorem le_fullSeminorm (p : CStarSeminorm (MonoidAlgebra ℂ G)) (x : MonoidAlgebra ℂ G) :
    p x ≤ fullSeminorm G x := CStarSeminorm.le_sSup _ _ _ (Set.mem_univ p) x

private def augmentation : MonoidAlgebra ℂ G →⋆ₐ[ℂ] ℂ where
  __ := MonoidAlgebra.lift ℂ ℂ G (1 : G →* ℂ)
  map_star' x := by
    change MonoidAlgebra.lift ℂ ℂ G (1 : G →* ℂ) (star x) =
      star (MonoidAlgebra.lift ℂ ℂ G (1 : G →* ℂ) x)
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp only [star_add, map_add, hx, hy]
    | single g z => simp [star_single]

/-- For every discrete group `G`, group element `g` and scalar `z ∈ ℂ`, the full
C*-seminorm of `z δ_g` is `‖z‖`: the trivial representation attains the upper bound.

Sources: Derived here from the full norm in Brown and Ozawa,
*C*-Algebras and Finite-Dimensional Approximations*, §2.5. -/
@[simp] theorem fullSeminorm_single (g : G) (z : ℂ) : fullSeminorm G (single g z) = ‖z‖ := by
  apply le_antisymm
  · exact CStarSeminorm.sSup_le _ _ _ fun p _ => single_le p g z
  · let p := CStarSeminorm.ofNonUnitalStarAlgHom (augmentation (G := G)).toNonUnitalStarAlgHom
    have hp : p (single g z) = ‖z‖ := by
      change ‖MonoidAlgebra.lift ℂ ℂ G (1 : G →* ℂ) (single g z)‖ = ‖z‖
      simp
    exact hp ▸ le_fullSeminorm p (single g z)

end FullGroupCStarAlgebra

open scoped FullGroupCStarAlgebra

/-- The full group C*-algebra `C*(G)` of a discrete group `G` is the separated completion
of its complex group ring for the supremum over all C*-seminorms, with `δ_g* = δ_{g⁻¹}`.

Sources: Brown and Ozawa, *C*-Algebras and Finite-Dimensional Approximations*, §2.5. -/
def FullGroupCStarAlgebra (G : Type*) [Group G] := (FullGroupCStarAlgebra.fullSeminorm G).Completion

/-- For a discrete group `G`, the full group algebra has the complex unital C*-algebra
structure induced by the separated completion for the universal group-ring seminorm.

Sources: Brown and Ozawa, *C*-Algebras and Finite-Dimensional Approximations*, §2.5. -/
instance FullGroupCStarAlgebra.instCStarAlgebra (G : Type*) [Group G] :
    CStarAlgebra (FullGroupCStarAlgebra G) :=
  (FullGroupCStarAlgebra.fullSeminorm G).completionCStarAlgebra
