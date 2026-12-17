/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierCoinducedLowDegree
public import Mathlib.Algebra.Group.End

/-!
# **The actual native low-degree map of inner conjugation**

For \(a\in G\), conjugation \(g\mapsto aga^{-1}\) and the coefficient
intertwiner \(x\mapsto a^{-1}x\) induce the identity on native \(H^1\)
and \(H^2\). The proofs retain the original cochains: their differences
are the explicit inner-conjugation boundaries. No cohomology isomorphism
or equality is assumed as an input.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]

/-- **The inner-conjugation coefficient morphism.** For a representation
\(A\) and \(a\in G\), the actual map \(a^{-1}:a^*A\to A\)
intertwines the conjugated and original group actions.

Source: derived here.
-/
def innerConjugationCoefficient (A : Rep k G) (a : G) :
    res (MulAut.conj a).toMonoidHom A ⟶ A := by
  refine Rep.ofHom ⟨A.ρ a⁻¹, ?_⟩
  intro g
  ext x
  change A.ρ a⁻¹ (A.ρ (a * g * a⁻¹) x) = A.ρ g (A.ρ a⁻¹ x)
  rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
  congr 1
  group

/-- **The actual coefficient reader.** The native intertwiner has
\(\psi_a(x)=a^{-1}x\).

Source: derived here.
-/
@[simp]
theorem innerConjugationCoefficient_apply (A : Rep k G) (a : G) (x : A) :
    (innerConjugationCoefficient A a).hom x = A.ρ a⁻¹ x := rfl

/-- **The coefficient intertwiner is natural.** For
\(\phi:A\to A\prime\), restricting \(\phi\) along inner conjugation
and then applying \(\psi_a\) gives
\((\mathrm{conj}_a)^*\phi;\psi_a^{A\prime}=\psi_a^A;\phi\).

Source: derived here.
-/
theorem innerConjugationCoefficient_naturality {A A' : Rep k G}
    (φ : A ⟶ A') (a : G) :
    (resFunctor (MulAut.conj a).toMonoidHom).map φ ≫ innerConjugationCoefficient A' a =
      innerConjugationCoefficient A a ≫ φ := by
  ext x
  exact (hom_comm_apply φ a⁻¹ x).symm

/-- **Inner conjugation induces the identity on native degree one.**
For every \(a\in G\), the actual map associated with
\((g\mapsto aga^{-1},x\mapsto a^{-1}x)\) equals \(1_{H^1(G,A)}\).

Source: derived here.
-/
theorem map_innerConjugation_H1 (A : Rep k G) (a : G) :
    map (MulAut.conj a).toMonoidHom (innerConjugationCoefficient A a) 1 = 𝟙 (H1 A) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine H1_induction_on x fun f => ?_
  change map (MulAut.conj a).toMonoidHom (innerConjugationCoefficient A a) 1
      (H1π A f) = H1π A f
  have hm := congrArg (fun m => m f)
    (H1π_comp_map (f := (MulAut.conj a).toMonoidHom)
      (φ := innerConjugationCoefficient A a))
  simp only [ConcreteCategory.comp_apply] at hm
  rw [hm]
  apply (H1π_eq_iff _ _).2
  refine ⟨f a⁻¹, ?_⟩
  funext g
  simp only [coe_mapCocycles₁]
  change A.ρ g (f a⁻¹) - f a⁻¹ = A.ρ a⁻¹ (f (a * g * a⁻¹)) - f g
  rw [cocycleOne_inner_conjugation]
  abel

/-- **Inner conjugation induces the identity on native degree two.**
For every \(a\in G\), the same actual group/coefficient pair equals
\(1_{H^2(G,A)}\). Its two-cocycle difference is \(d^1b\), with
\(b(g)=a^{-1}(z(aga^{-1},a)-z(a,g))\).

Source: derived here.
-/
theorem map_innerConjugation_H2 (A : Rep k G) (a : G) :
    map (MulAut.conj a).toMonoidHom (innerConjugationCoefficient A a) 2 = 𝟙 (H2 A) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine H2_induction_on x fun f => ?_
  change map (MulAut.conj a).toMonoidHom (innerConjugationCoefficient A a) 2
      (H2π A f) = H2π A f
  have hm := congrArg (fun m => m f)
    (H2π_comp_map (f := (MulAut.conj a).toMonoidHom)
      (φ := innerConjugationCoefficient A a))
  simp only [ConcreteCategory.comp_apply] at hm
  rw [hm]
  apply (H2π_eq_iff _ _).2
  refine ⟨fun g => A.ρ a⁻¹ (f (a * g * a⁻¹, a) - f (a, g)), ?_⟩
  funext g
  rcases g with ⟨g₁, g₂⟩
  simp only [coe_mapCocycles₂]
  change (d₁₂ A).hom (fun g => A.ρ a⁻¹ (f (a * g * a⁻¹, a) - f (a, g))) (g₁, g₂) =
    A.ρ a⁻¹ (f (a * g₁ * a⁻¹, a * g₂ * a⁻¹)) - f (g₁, g₂)
  exact (cocycleTwo_inner_conjugation A f a g₁ g₂).symm

end groupCohomology
