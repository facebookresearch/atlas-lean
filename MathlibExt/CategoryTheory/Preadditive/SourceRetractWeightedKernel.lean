/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SourceRetractBlockFaithfulness

/-!
# Weighted original source maps act by the weight on the actual kernel

For the actual source projector \(p=i\circ r\), an original source arrow
\(w=p+n(1-p)\), \(n\in\mathbb Z\), acts on the restriction kernel by
integer multiplication \(n\). This is a raw precomposition calculation
on original arrows, with no new endomorphism or splitting factory.

For a supplied source comparison with this weighted larger arrow, the native
kernel component has the same integer reader. Whole equality reflection
therefore reduces to the smaller component and actual kernel torsion.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uA uB

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {X Y : C} (r : Retract X Y) (Z : C) {A : Type uA} [Ring A]
  (ρ : A →+* Subring.centralizer ({retractEndProjector r} : Set (End Y)))

/-- **The original weighted source arrow acts by its integer weight on the kernel.**
If \(w=p+n(1-p)\) for the actual source projector, and \(Rf=0\), then
\(f\circ w=nf\). The weight formula concerns the original source arrow.

Source: derived here.
-/
theorem weightedSource_comp_kernel (n : ℤ) (w : Y ⟶ Y)
    (hw : w = (retractEndProjector r).asHom +
      n • (𝟙 Y - (retractEndProjector r).asHom)) (f : Y ⟶ Z) :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    f ∈ (restrictSourceCoefficients r Z ρ).ker → w ≫ f = n • f := by
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  intro hf
  change r.i ≫ f = 0 at hf
  have hp : (retractEndProjector r).asHom ≫ f = 0 := by
    change (r.r ≫ r.i) ≫ f = 0
    rw [Category.assoc, hf, comp_zero]
  rw [hw, Preadditive.add_comp, Preadditive.zsmul_comp,
    Preadditive.sub_comp, Category.id_comp, hp, sub_zero, zero_add]

variable {X' : C} {u : X ⟶ X'} {v : Y ⟶ Y} (h : RetractArrow u v)
  {B : Type uB} [Ring B]
  (ρ' : A →+* Subring.centralizer ({retractEndProjector h.left} : Set (End Y)))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} : Set (End Y)))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ' a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)
  (n : ℤ)
  (hw : v = (retractEndProjector h.right).asHom +
    n • (𝟙 Y - (retractEndProjector h.right).asHom))

/-- **The actual kernel comparison has the original integer-weight reader.**
For a supplied source comparison with \(v=p'+n(1-p')\), its native kernel
map sends an original kernel arrow \(x\) to \(nx\), as an underlying arrow.

Source: derived here.
-/
theorem weightedSourceKernelComparison_val :
    letI := largerSourceCoefficients h.left Z ρ'
    letI := smallerSourceCoefficients h.left Z ρ'
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    ∀ x : (restrictSourceCoefficients h.right Z (σ.comp χ)).ker,
      (sourceKernelComparison Z h ρ' σ χ hv x).val = n • x.val := by
  letI := largerSourceCoefficients h.left Z ρ'
  letI := smallerSourceCoefficients h.left Z ρ'
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  intro x
  exact weightedSource_comp_kernel h.right Z (σ.comp χ) n v hw x.val x.property

/-- **The weighted kernel comparison is injective exactly when its kernel has no weight torsion.**
For the actual weighted source diagram, injectivity is equivalent to
\(nx=0\Rightarrow x=0\) on its original native restriction kernel.

Source: derived here.
-/
theorem weightedSourceKernelComparison_injective_iff :
    letI := largerSourceCoefficients h.left Z ρ'
    letI := smallerSourceCoefficients h.left Z ρ'
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    Function.Injective (sourceKernelComparison Z h ρ' σ χ hv) ↔
      ∀ x : (restrictSourceCoefficients h.right Z (σ.comp χ)).ker,
        n • x.val = 0 → x = 0 := by
  letI := largerSourceCoefficients h.left Z ρ'
  letI := smallerSourceCoefficients h.left Z ρ'
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  constructor
  · intro hi x hx
    apply hi
    apply Subtype.ext
    rw [weightedSourceKernelComparison_val, weightedSourceKernelComparison_val]
    exact hx.trans (smul_zero n).symm
  · intro ht x y he
    have hn := congrArg Subtype.val he
    rw [weightedSourceKernelComparison_val, weightedSourceKernelComparison_val] at hn
    have hz : n • (x - y).val = 0 := by
      change n • (x.val - y.val) = 0
      rw [smul_sub, hn, sub_self]
    exact sub_eq_zero.mp (ht (x - y) hz)

/-- **Integer torsion makes the actual weighted kernel component zero.**
If the original hom group is killed by \(n\), the weighted source diagram
has zero native kernel comparison, proved from its original integer reader.

Source: derived here.
-/
theorem weightedSourceKernelComparison_eq_zero
    (hTorsion : ∀ f : Y ⟶ Z, n • f = 0) :
    letI := largerSourceCoefficients h.left Z ρ'
    letI := smallerSourceCoefficients h.left Z ρ'
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    sourceKernelComparison Z h ρ' σ χ hv = 0 := by
  letI := largerSourceCoefficients h.left Z ρ'
  letI := smallerSourceCoefficients h.left Z ρ'
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [weightedSourceKernelComparison_val]
  exact hTorsion x.val

end CategoryTheory.Limits.WeightedKernel
