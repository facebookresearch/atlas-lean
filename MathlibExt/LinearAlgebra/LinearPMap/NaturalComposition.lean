/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.LinearAlgebra.LinearPMap
public import MathlibExt.LinearAlgebra.SemilinearPMap.NaturalComposition

/-!
# Natural-domain composition of partial semilinear maps

Let R,S,T be rings, E,F,G modules with additive group structures, and σ:R→S, τ:S→T,
ρ:R→T homomorphisms with RingHomCompTriple σ τ ρ. For partial semilinear maps B:E⇀F and
A:F⇀G, the ρ-semilinear composite has domain {x∈D_B | B(x)∈D_A} and value A(B(x)).
It uses Mathlib's domain restriction and composition. Ordinary partial linear maps agree
with the semiring presentation on this domain and its values.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LinearPMap

section Semilinear

universe uR uS uT uE uF uG
variable {R : Type uR} {S : Type uS} {T : Type uT}
variable [Ring R] [Ring S] [Ring T]
variable {sigma : R →+* S} {tau : S →+* T} {rho : R →+* T}
variable [RingHomCompTriple sigma tau rho]
variable {E : Type uE} [AddCommGroup E] [Module R E]
variable {F : Type uF} [AddCommGroup F] [Module S F]
variable {G : Type uG} [AddCommGroup G] [Module T G]

/-- For partial σ-semilinear B:E⇀F and τ-semilinear A:F⇀G over rings and additive groups, with
RingHomCompTriple σ τ ρ, construct the ρ-semilinear composite on {x∈D_B | B(x)∈D_A} by stock
domain restriction and composition. -/
noncomputable def naturalComp (A : F →ₛₗ.[tau] G) (B : E →ₛₗ.[sigma] F) :
    E →ₛₗ.[rho] G := by
  let D : Submodule R E := (Submodule.comap B.toFun A.domain).map B.domain.subtype
  refine A.comp (B.domRestrict D) ?_
  intro x
  obtain ⟨y, hy, hyx⟩ := x.property.1
  rw [LinearPMap.domRestrict_apply (f := B) (S := D) (x := x) (y := y) hyx.symm]
  exact hy

/-- For partial σ- and τ-semilinear maps over rings and additive groups with composition triple
σ,τ,ρ, the natural composite domain is B⁻¹(D_A) inside D_B, included into E. -/
theorem domain_naturalComp (A : F →ₛₗ.[tau] G) (B : E →ₛₗ.[sigma] F) :
    (A.naturalComp (rho := rho) B).domain =
      (Submodule.comap B.toFun A.domain).map B.domain.subtype := by
  change (Submodule.comap B.toFun A.domain).map B.domain.subtype ⊓ B.domain =
    (Submodule.comap B.toFun A.domain).map B.domain.subtype
  apply inf_eq_left.mpr
  rintro x ⟨y, _hy, hyx⟩
  exact hyx ▸ y.property

/-- For partial σ- and τ-semilinear maps over rings and additive groups with composition triple
σ,τ,ρ, x belongs to the natural composite domain exactly when x∈D_B and B(x)∈D_A. -/
theorem mem_domain_naturalComp (A : F →ₛₗ.[tau] G) (B : E →ₛₗ.[sigma] F) (x : E) :
    x ∈ (A.naturalComp (rho := rho) B).domain ↔
      ∃ hx : x ∈ B.domain, B ⟨x, hx⟩ ∈ A.domain := by
  rw [domain_naturalComp]
  constructor
  · rintro ⟨y, hy, hyx⟩
    subst x
    exact ⟨y.property, hy⟩
  · rintro ⟨hx, hBx⟩
    exact ⟨⟨x, hx⟩, hBx, rfl⟩

/-- For partial σ- and τ-semilinear maps over rings and additive groups with composition triple
σ,τ,ρ, the natural composite evaluates as A(B(x)), using the supplied witnesses of x∈D_B and
B(x)∈D_A. -/
theorem naturalComp_apply (A : F →ₛₗ.[tau] G) (B : E →ₛₗ.[sigma] F)
    (x : E) (hx : x ∈ (A.naturalComp (rho := rho) B).domain)
    (hxB : x ∈ B.domain) (hBx : B ⟨x, hxB⟩ ∈ A.domain) :
    A.naturalComp (rho := rho) B ⟨x, hx⟩ = A ⟨B ⟨x, hxB⟩, hBx⟩ := by
  change A.toFun _ = A.toFun _
  apply congrArg A.toFun
  apply Subtype.ext
  apply congrArg B.toFun
  exact Subtype.ext rfl

end Semilinear

section LinearCompatibility

universe uR uE uF uG
variable {R : Type uR} [Ring R]
variable {E : Type uE} [AddCommGroup E] [Module R E]
variable {F : Type uF} [AddCommGroup F] [Module R F]
variable {G : Type uG} [AddCommGroup G] [Module R G]

/-- For ordinary partial linear maps between modules over a ring with additive group structures,
conversion to SemilinearPMap preserves the natural composite as a partial map, including its
domain and values. -/
theorem ofLinearPMap_naturalComp (A : F →ₗ.[R] G) (B : E →ₗ.[R] F) :
    SemilinearPMap.ofLinearPMap (A.naturalComp B) =
      (SemilinearPMap.ofLinearPMap A).naturalComp (SemilinearPMap.ofLinearPMap B) := by
  apply SemilinearPMap.ext
  · change (A.naturalComp B).domain =
      (Submodule.comap B.toFun A.domain).map B.domain.subtype
    exact domain_naturalComp A B
  · intro x y hxy
    change A.toFun _ = A.toFun _
    apply congrArg A.toFun
    apply Subtype.ext
    apply congrArg B.toFun
    exact Subtype.ext hxy

end LinearCompatibility

end LinearPMap
