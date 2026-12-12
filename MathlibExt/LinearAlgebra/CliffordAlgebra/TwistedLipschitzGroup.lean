/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import MathlibExt.LinearAlgebra.ExteriorAlgebra.Parity

/-!
# The twisted stabilizer of the Clifford vector space

The stabilizer definition of the Lipschitz group uses all units preserving the vector space
under grade-twisted conjugation. It does not require a factorization into invertible vectors.
Finite dimensionality turns one-sided preservation into an automorphism of the vector space.

## Main definitions

- `CliffordAlgebra.twistedLipschitzGroup`: the stabilizer defined by the one-sided test on vectors.
- `CliffordAlgebra.evenTwistedLipschitzGroup`: its even subgroup.
- `CliffordAlgebra.twistedLipschitzRepresentation`: its twisted action on the original space.
-/

public section

namespace CliffordAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)

private def sandwich (x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q :=
  ((Units.map involute.toMonoidHom x).mulLeftLinearEquiv K _).trans (x⁻¹.mulRightLinearEquiv K)

private lemma sandwich_mul (x y : (CliffordAlgebra Q)ˣ) (b : CliffordAlgebra Q) :
    sandwich Q (x * y) b = sandwich Q x (sandwich Q y b) := by
  simp [sandwich, mul_assoc]

variable [Invertible (2 : K)]

private lemma injective_ι : Function.Injective (ι Q) := by
  intro a b h
  apply (ExteriorAlgebra.ι_inj K a b).mp
  simpa [equivExterior] using congrArg (equivExterior Q) h

variable [FiniteDimensional K V]

private noncomputable def onVectors (x : (CliffordAlgebra Q)ˣ)
    (hx : ∀ v, sandwich Q x (ι Q v) ∈ (ι Q).range) : V ≃ₗ[K] V :=
  let e := LinearEquiv.ofInjective (ι Q) (injective_ι Q)
  let T := (sandwich Q x).toLinearMap.comp (ι Q)
  let f := e.symm.toLinearMap.comp (T.codRestrict _ hx)
  LinearEquiv.ofInjectiveEndo f fun _ _ h ↦ (injective_ι Q) ((sandwich Q x).injective
    (Subtype.ext_iff.mp (e.symm.injective h)))

private lemma ι_onVectors (x : (CliffordAlgebra Q)ˣ)
    (hx : ∀ v, sandwich Q x (ι Q v) ∈ (ι Q).range) (v : V) :
    ι Q (onVectors Q x hx v) = sandwich Q x (ι Q v) :=
  LinearEquiv.ofInjective_symm_apply (ι Q) (h := injective_ι Q) _

/-- **Twisted Lipschitz group.** For a finite-dimensional quadratic space $(V,Q)$ over a field
of characteristic different from two, take the Clifford units $x$ such that
$\alpha(x)vx^{-1}$ is a vector for every $v\in V$, where $\alpha$ is the grade involution.
These units form a subgroup; the quadratic form need not be nondegenerate.

Source: D. Lundholm and L. Svensson, *Clifford algebra, geometric algebra, and applications*,
§6.1, Definition 6.1, p. 58 (https://arxiv.org/pdf/0907.5356v1), defines the stabilizer for
nondegenerate real spaces; verifying the subgroup laws is posed as an exercise in §6.1,
Exercise 6.1, p. 60. The extension to arbitrary forms over fields of characteristic different
from two is derived here. -/
@[expose] noncomputable def twistedLipschitzGroup : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {x | ∀ v, involute (x : CliffordAlgebra Q) * ι Q v * ↑x⁻¹ ∈ (ι Q).range}
  one_mem' := by simp
  mul_mem' {x y} hx hy v := by
    change sandwich Q (x * y) (ι Q v) ∈ _
    obtain ⟨w, hw⟩ := hy v
    change ι Q w = sandwich Q y (ι Q v) at hw
    rw [sandwich_mul, ← hw]
    exact hx w
  inv_mem' {x} hx v := by
    change ∀ w, sandwich Q x (ι Q w) ∈ (ι Q).range at hx
    change sandwich Q x⁻¹ (ι Q v) ∈ _
    obtain ⟨w, rfl⟩ := (onVectors Q x hx).surjective v
    refine ⟨w, ?_⟩
    rw [ι_onVectors, ← sandwich_mul, inv_mul_cancel, show sandwich Q 1 = 1 by ext; simp [sandwich]]
    rfl

omit [FiniteDimensional K V] in
private lemma even_iff_fixed (a : CliffordAlgebra Q) : a ∈ even Q ↔ involute a = a := by
  change a ∈ evenOdd Q 0 ↔ _
  rw [evenOdd_eq_parityPiece Q (fun x hx ↦ (smul_eq_zero.mp hx).resolve_left
    (isUnit_of_invertible (2 : K)).ne_zero), AlgHom.mem_parityPiece_zero]

/-- **Even twisted Lipschitz subgroup.** The units of the twisted Lipschitz group whose
Clifford values lie in the even subalgebra form its even subgroup.

Source: D. Lundholm and L. Svensson, *Clifford algebra, geometric algebra, and applications*,
§6.1, Definitions 6.1–6.2 and the discussion after Definition 6.2, pp. 58–59
(https://arxiv.org/pdf/0907.5356v1), for the real nondegenerate stabilizer and the subgroup of
even units. Their intersection for arbitrary forms in characteristic different from two is
derived here. -/
@[expose] noncomputable def evenTwistedLipschitzGroup : Subgroup (twistedLipschitzGroup Q) where
  carrier := {x | (x.val : CliffordAlgebra Q) ∈ even Q}
  one_mem' := (even Q).one_mem
  mul_mem' := (even Q).mul_mem
  inv_mem' {x} hx := by
    apply (even_iff_fixed Q _).mpr
    have h : Units.map involute.toMonoidHom x.val = x.val :=
      Units.ext ((even_iff_fixed Q _).mp hx)
    exact congrArg Units.val (map_inv (Units.map involute.toMonoidHom) x.val |>.trans
      (congrArg (·⁻¹) h))

/-- **Twisted adjoint representation on vectors.** Grade-twisted conjugation gives a group
homomorphism from the twisted Lipschitz group to $\mathrm{GL}(V)$, with the factor $\alpha(x)$
on the left and $x^{-1}$ on the right.

Source: D. Lundholm and L. Svensson, *Clifford algebra, geometric algebra, and applications*,
§6.1, Definition 6.2 and the following paragraph, p. 59 (https://arxiv.org/pdf/0907.5356v1),
state the twisted action and its multiplicativity for units of the real nondegenerate algebra.
Verification is posed as an exercise in §6.1, Exercise 6.2, p. 60. The restriction to vectors is
stated in §6.3, Lemma 6.7, p. 63. The extension to arbitrary forms over fields of characteristic
different from two is derived here. -/
noncomputable def twistedLipschitzRepresentation : twistedLipschitzGroup Q →* (V ≃ₗ[K] V) where
  toFun x := onVectors Q x.val x.property
  map_one' := by
    ext v
    apply injective_ι Q
    exact (ι_onVectors Q _ _ v).trans (by simp [sandwich])
  map_mul' x y := by
    ext v
    apply injective_ι Q
    calc
      _ = sandwich Q (x.val * y.val) (ι Q v) := ι_onVectors Q _ _ _
      _ = sandwich Q x.val (sandwich Q y.val (ι Q v)) := sandwich_mul Q _ _ _
      _ = ι Q (onVectors Q x.val x.property (onVectors Q y.val y.property v)) :=
        (congrArg (sandwich Q x.val) (ι_onVectors Q y.val y.property v).symm).trans
          (ι_onVectors Q x.val x.property _).symm

/-- **Vector formula for the twisted action.** Embedding the transformed vector in the Clifford
algebra gives $\alpha(x)\,v\,x^{-1}$.

Source: D. Lundholm and L. Svensson, *Clifford algebra, geometric algebra, and applications*,
§6.1, Definition 6.2, p. 59 (https://arxiv.org/pdf/0907.5356v1), for nondegenerate real spaces.
The extension to arbitrary forms over fields of characteristic different from two is
derived here. -/
theorem ι_twistedLipschitzRepresentation (x : twistedLipschitzGroup Q) (v : V) :
    ι Q (twistedLipschitzRepresentation Q x v) = involute (x.val : CliffordAlgebra Q) *
      ι Q v * ↑(x.val⁻¹) := ι_onVectors Q x.val x.property v

end CliffordAlgebra
