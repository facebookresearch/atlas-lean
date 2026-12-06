/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.AugmentedSmoothGermInvariance
public import Mathlib.Order.Filter.Germ.Basic
import MathlibExt.Analysis.Calculus.ContDiffGermExtension
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Factorization through smooth germs

The germs with a smooth representative form a subalgebra of `Filter.Germ (𝓝 x) ℝ`.
When smooth bump functions exist, a representative need only be smooth on an open
neighborhood of `x`. An augmented homomorphism reducing to evaluation at `x` descends
uniquely to this subalgebra if elements of augmentation one are units.
-/

public section

noncomputable section

open Filter
open scoped ContDiff Topology

namespace ContDiffTaylor

/-- The real scalar algebra structure on germs at a point, induced by constant functions. -/
scoped instance germRealAlgebra {E : Type*} [TopologicalSpace E] (x : E) :
    Algebra ℝ (Germ (𝓝 x) ℝ) :=
  ((Germ.coeRingHom (𝓝 x)).comp (algebraMap ℝ (E → ℝ))).toAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Take the native germ of a globally smooth function. -/
def toGerm (x : E) : smoothFunctions E →ₐ[ℝ] Germ (𝓝 x) ℝ where
  toRingHom := (Germ.coeRingHom (𝓝 x)).comp (smoothFunctions E).subtype
  commutes' _ := rfl

/-- The subalgebra of real germs at `x` represented by globally smooth scalar functions. -/
def smoothGerms (x : E) : Subalgebra ℝ (Germ (𝓝 x) ℝ) := (toGerm x).range

/-- The germ map with codomain the subalgebra of smooth germs. -/
def smoothGerm (x : E) : smoothFunctions E →ₐ[ℝ] smoothGerms x := (toGerm x).rangeRestrict

/-- The underlying germ of `smoothGerm x f` is the class of the actual function `f`. -/
@[simp] theorem smoothGerm_val (x : E) (f : smoothFunctions E) :
    (smoothGerm x f).val = (f.val : Germ (𝓝 x) ℝ) := by
  unfold smoothGerm toGerm
  rfl

/-- Every smooth germ has a globally smooth representative. -/
theorem smoothGerm_surjective (x : E) : Function.Surjective (smoothGerm x) :=
  (toGerm x).rangeRestrict_surjective

/-- On a real normed space with smooth bumps, membership in `smoothGerms x` is equivalent to
having a representative smooth on some open neighborhood of `x`. -/
theorem mem_smoothGerms_iff [HasContDiffBump E] {x : E} {a : Germ (𝓝 x) ℝ} :
    a ∈ smoothGerms x ↔ ∃ (f : E → ℝ) (s : Set E),
      IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ ∞ f s ∧ (f : Germ (𝓝 x) ℝ) = a := by
  constructor
  · rintro ⟨f, hf⟩
    have hsmooth : ContDiff ℝ ∞ f.val := f.property
    exact ⟨f.val, Set.univ, isOpen_univ, Set.mem_univ x, hsmooth.contDiffOn, hf⟩
  · rintro ⟨f, s, hs, hx, hf, rfl⟩
    obtain ⟨g, hg, heq⟩ := hf.exists_contDiff_eventuallyEq hs hx
    exact ⟨⟨g, hg⟩, heq.germ_eq⟩

/-- A function smooth on an open neighborhood of `x` determines its literal class in the
smooth germ subalgebra, even if the function is not globally smooth. -/
def smoothGermOfContDiffOn [HasContDiffBump E] {x : E} {f : E → ℝ} {s : Set E}
    (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) (hx : x ∈ s) : smoothGerms x :=
  ⟨f, mem_smoothGerms_iff.2 ⟨f, s, hs, hx, hf, rfl⟩⟩

/-- The class of a locally smooth function has that function as its underlying native germ. -/
@[simp] theorem smoothGermOfContDiffOn_val [HasContDiffBump E] {x : E}
    {f : E → ℝ} {s : Set E} (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) (hx : x ∈ s) :
    (smoothGermOfContDiffOn hf hs hx).val = (f : Germ (𝓝 x) ℝ) := by
  unfold smoothGermOfContDiffOn
  rfl

/-- A globally smooth function that agrees with a local representative has the same class
in the smooth germ subalgebra. -/
theorem smoothGermOfContDiffOn_eq [HasContDiffBump E] {x : E} {f : E → ℝ} {s : Set E}
    (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) (hx : x ∈ s) {g : smoothFunctions E}
    (h : f =ᶠ[𝓝 x] g.val) : smoothGermOfContDiffOn hf hs hx = smoothGerm x g :=
  Subtype.ext h.germ_eq

section Factorization

variable [HasContDiffBump E] {W : Type*} [Semiring W] [Algebra ℝ W]
variable (ε : W →ₐ[ℝ] ℝ) (hunit : ∀ w, ε w = 1 → IsUnit w)
variable (φ : smoothFunctions E →ₐ[ℝ] W) {x : E} (hbase : ∀ q, ε (φ q) = q.val x)

include hunit hbase in
private theorem smoothGerm_ker_le :
    RingHom.ker (smoothGerm x) ≤ RingHom.ker φ := by
  intro f hf
  have hz : smoothGerm x f = 0 := RingHom.mem_ker.mp hf
  have h : (f.val : Germ (𝓝 x) ℝ) = ((0 : smoothFunctions E).val : Germ (𝓝 x) ℝ) :=
    congrArg Subtype.val hz
  exact RingHom.mem_ker.mpr
    ((algHom_eq_of_eventuallyEq ε hunit φ hbase (Germ.coe_eq.mp h)).trans (map_zero φ))

/-- The homomorphism on the actual smooth germ subalgebra induced by an augmented algebra map
reducing to evaluation. The kernel inclusion comes from germ invariance. -/
def liftSmoothGerm : smoothGerms x →ₐ[ℝ] W :=
  let germEquiv := Ideal.quotientKerAlgEquivOfSurjective (smoothGerm_surjective x)
  (Ideal.Quotient.liftₐ (RingHom.ker (smoothGerm x)) φ (fun _ hf ↦ RingHom.mem_ker.mp
    (smoothGerm_ker_le ε hunit φ hbase hf))).comp germEquiv.symm.toAlgHom

/-- The induced homomorphism on germs recovers the original value on every smooth
representative. -/
@[simp] theorem liftSmoothGerm_apply (f : smoothFunctions E) :
    liftSmoothGerm ε hunit φ hbase (smoothGerm x f) = φ f := by
  unfold liftSmoothGerm
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
  rfl

/-- On a locally smooth representative, the descended map takes the value of any globally
smooth function agreeing with that representative near `x`. -/
theorem liftSmoothGerm_of_contDiffOn {f : E → ℝ} {s : Set E}
    (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) (hx : x ∈ s) {g : smoothFunctions E}
    (h : f =ᶠ[𝓝 x] g.val) :
    liftSmoothGerm ε hunit φ hbase (smoothGermOfContDiffOn hf hs hx) = φ g := by
  rw [smoothGermOfContDiffOn_eq hf hs hx h, liftSmoothGerm_apply]

/-- The induced homomorphism factors the original map through the smooth germ map. -/
theorem liftSmoothGerm_comp : (liftSmoothGerm ε hunit φ hbase).comp (smoothGerm x) = φ :=
  AlgHom.ext (liftSmoothGerm_apply ε hunit φ hbase)

/-- A homomorphism from smooth germs inducing the original map is uniquely determined. -/
theorem liftSmoothGerm_unique (ψ : smoothGerms x →ₐ[ℝ] W)
    (hψ : ψ.comp (smoothGerm x) = φ) : ψ = liftSmoothGerm ε hunit φ hbase := by
  apply AlgHom.ext
  intro a
  obtain ⟨f, rfl⟩ := smoothGerm_surjective x a
  exact (DFunLike.congr_fun hψ f).trans (liftSmoothGerm_apply ε hunit φ hbase f).symm

end Factorization

end ContDiffTaylor
