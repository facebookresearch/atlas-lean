/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RepresentationTheory.Coinduced

/-!
# **An actual identity-coset section of the original coinduction counit**

For any subgroup \(S\le G\) and \(S\)-representation \(A\), define
\(j_A(a)(g)=g a\) for \(g\in S\), and zero otherwise. This is an actual coinduced
function, and \(j_A:A\to\operatorname{Res}_S^G\operatorname{Coind}_S^G A\) intertwines
the given \(S\)-actions. The original restriction/coinduction counit evaluates at
\(1\), so \(j_A\gg\varepsilon_A=1_A\). No finite-index assumption is needed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace Rep

universe u
variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G)

/-- **The original identity-coset function of a coefficient.**
For \(a\in A\), the function is \(g a\) on the original subgroup \(S\), and zero elsewhere.

Source: derived here. -/
def coindIdentityCosetFunction (A : Rep.{u} k S) (a : A) : G → A := by
  classical
  exact fun g => if h : g ∈ S then A.ρ ⟨g, h⟩ a else 0

/-- **The original identity-coset function is coinduction-equivariant.**
For \(s\in S\), \(j_A(a)(sx)=s\,j_A(a)(x)\).

Source: derived here. -/
theorem coindIdentityCosetFunction_equivariant (A : Rep.{u} k S) (a : A) (s : S) (x : G) :
    coindIdentityCosetFunction S A a ((s : G) * x) =
      A.ρ s (coindIdentityCosetFunction S A a x) := by
  classical
  by_cases hx : x ∈ S
  · have hsx : (s : G) * x ∈ S := S.mul_mem s.property hx
    simp only [coindIdentityCosetFunction, dif_pos hsx, dif_pos hx]
    change A.ρ (s * ⟨x, hx⟩) a = A.ρ s (A.ρ ⟨x, hx⟩ a)
    simpa only [map_mul]
  · have hsx : ¬ (s : G) * x ∈ S := by
      intro h
      exact hx (by simpa only [inv_mul_cancel_left] using S.mul_mem (S.inv_mem s.property) h)
    simp only [coindIdentityCosetFunction, dif_neg hsx, dif_neg hx, map_zero]

/-- **The original identity-coset function reads its coefficient at one.**
The actual function satisfies \(j_A(a)(1)=a\).

Source: derived here. -/
theorem coindIdentityCosetFunction_one (A : Rep.{u} k S) (a : A) :
    coindIdentityCosetFunction S A a 1 = a := by
  classical
  simp only [coindIdentityCosetFunction, dif_pos S.one_mem]
  change A.ρ (1 : S) a = a
  simpa only [map_one]

/-- **The actual coinduction counit has an identity-coset coefficient section.**
The morphism \(j_A:A\to\operatorname{Res}_S^G\operatorname{Coind}_S^G A\)
uses the original identity-coset functions and the given \(S\)-actions.

Source: derived here. -/
def resCoindIdentityCosetSection (A : Rep.{u} k S) :
    A ⟶ res S.subtype (coind S.subtype A) :=
  ofHom
    { toFun a := ⟨coindIdentityCosetFunction S A a,
        coindIdentityCosetFunction_equivariant S A a⟩
      map_add' a b := by
        classical
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ S <;> simp [coindIdentityCosetFunction, hx, map_add]
      map_smul' r a := by
        classical
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ S <;> simp [coindIdentityCosetFunction, hx, map_smul]
      isIntertwining' s := by
        classical
        ext a : 1
        apply Subtype.ext
        funext x
        change coindIdentityCosetFunction S A (A.ρ s a) x =
          coindIdentityCosetFunction S A a (x * (s : G))
        by_cases hx : x ∈ S
        · have hxs : x * (s : G) ∈ S := S.mul_mem hx s.property
          simp only [coindIdentityCosetFunction, dif_pos hx, dif_pos hxs]
          change A.ρ ⟨x, hx⟩ (A.ρ s a) = A.ρ (⟨x, hx⟩ * s) a
          simpa only [map_mul]
        · have hxs : ¬ x * (s : G) ∈ S := by
            intro h
            exact hx (by
              simpa only [mul_inv_cancel_right] using S.mul_mem h (S.inv_mem s.property))
          simp only [coindIdentityCosetFunction, dif_neg hx, dif_neg hxs] }

/-- **The original restriction/coinduction counit reads the actual value at one.**
For \(f\in\operatorname{Coind}_S^G A\), \(\varepsilon_A(f)=f(1)\).

Source: derived here. -/
theorem resCoindCounit_apply (A : Rep.{u} k S) (f : res S.subtype (coind S.subtype A)) :
    ((resCoindAdjunction.{u} k S.subtype).counit.app A).hom f = f.val 1 := rfl

/-- **The actual identity-coset map splits the original counit.**
The two original morphisms satisfy \(j_A\gg\varepsilon_A=1_A\).

Source: derived here. -/
theorem resCoindIdentityCosetSection_counit (A : Rep.{u} k S) :
    resCoindIdentityCosetSection S A ≫ (resCoindAdjunction.{u} k S.subtype).counit.app A = 𝟙 A := by
  ext a
  change ((resCoindAdjunction.{u} k S.subtype).counit.app A).hom
    ((resCoindIdentityCosetSection S A).hom a) = a
  rw [resCoindCounit_apply]
  exact coindIdentityCosetFunction_one S A a

/-- **The actual identity-coset section is natural in coefficient morphisms.**
For \(f:A\to B\), the original maps satisfy
\(f\gg j_B=j_A\gg\operatorname{Res}_S^G\operatorname{Coind}_S^G(f)\).

Source: derived here. -/
@[reassoc]
theorem resCoindIdentityCosetSection_naturality {A B : Rep.{u} k S} (f : A ⟶ B) :
    f ≫ resCoindIdentityCosetSection S B = resCoindIdentityCosetSection S A ≫
      (resFunctor S.subtype).map (coindMap S.subtype f) := by
  classical
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext x
  change coindIdentityCosetFunction S B (f.hom a) x =
    f.hom (coindIdentityCosetFunction S A a x)
  by_cases hx : x ∈ S
  · simp only [coindIdentityCosetFunction, dif_pos hx]
    exact (hom_comm_apply f ⟨x, hx⟩ a).symm
  · simp only [coindIdentityCosetFunction, dif_neg hx, map_zero]

/-- **The original coinduction counit is epic for every subgroup.**
The actual section \(j_A\) proves that \(\varepsilon_A\) is epic without finite index.

Source: derived here. -/
instance resCoindCounit_epi (A : Rep.{u} k S) :
    Epi ((resCoindAdjunction.{u} k S.subtype).counit.app A) := by
  haveI : Epi (resCoindIdentityCosetSection S A ≫
      (resCoindAdjunction.{u} k S.subtype).counit.app A) := by
    rw [resCoindIdentityCosetSection_counit]
    infer_instance
  exact epi_of_epi (resCoindIdentityCosetSection S A) _

end Rep
