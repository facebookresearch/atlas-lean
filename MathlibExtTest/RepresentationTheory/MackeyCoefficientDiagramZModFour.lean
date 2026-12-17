/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.MackeyCoefficientDiagrams
public import MathlibExtTest.RepresentationTheory.SchreierStabilizerOrderFour
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# **A nonidentity coefficient diagram on a nonzero second-cohomology class**

Use the original \(C_4\), its order-two subgroup \(H\), and trivial
coefficients \(A=\mathbb Z/4\). The carry two-cocycle on \(H\) gives a
nonzero class in \(H^2(H,A)\). The existing coefficient \(2\operatorname{id}_A\)
defines a nonzero, nonidentity endomorphism of the actual parallel-pair
diagram \(\operatorname{id}_A,2\operatorname{id}_A\). It commutes with
the actual Mackey natural transformation and kills the nonzero class.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits groupCohomology
open SchreierOrderFour SchreierOrderFourTransfer SchreierMackeyOrderFour
open SchreierStabilizerOrderFour SchreierCoefficientTwo

namespace MackeyCoefficientDiagramZModFour

/-- **The concrete corestriction decisions are classical.** For \(L\le X\),
the relation \(Lx=Ly\) is decidable in classical logic.

Source: derived here.
-/
noncomputable local instance {X : Type} [Group X] (L : Subgroup X) :
    DecidableRel (QuotientGroup.rightRel L) := Classical.decRel _

/-- **The carry two-cochain uses the original order-two multiplication.**
For \(h,k\in H\), let \(z(h,k)=1\) when both are nonidentity and zero otherwise.

Source: derived here.
-/
def carry : H × H → A := fun p => if p.1 = 1 ∨ p.2 = 1 then 0 else 1

/-- **The actual carry cochain is a two-cocycle.** It satisfies
\(z(hk,l)+z(h,k)=z(k,l)+z(h,kl)\) with the trivial coefficient action.

Source: derived here.
-/
def carryCocycle : cocycles₂ (Rep.res H.subtype A) :=
  ⟨carry, by
    rw [mem_cocycles₂_iff]
    change ∀ h k l : H, carry (h * k, l) + carry (h, k) = carry (k, l) + carry (h, k * l)
    decide⟩

/-- **The carry class is the original quotient projection.** Put
\(\zeta=\pi_H^2(z)\in H^2(H,A)\).

Source: derived here.
-/
def zeta : H2 (Rep.res H.subtype A) := H2π (Rep.res H.subtype A) carryCocycle

/-- **Doubling a residue modulo four is never one.** For \(x\in A\),
\(x+x\ne1\).

Source: derived here.
-/
theorem twice_ne_one : ∀ x : A, x + x ≠ 1 := by decide

/-- **The carry class is nonzero in actual second cohomology.**
A boundary equal to \(z\) would force \(b(1)=0\) and \(2b(s)=1\),
contradicting the residue calculation in \(\mathbb Z/4\).

Source: derived here.
-/
theorem zeta_ne_zero : zeta ≠ 0 := by
  intro hz
  obtain ⟨b, hb⟩ := (H2π_eq_zero_iff carryCocycle).mp hz
  have h₁ := congrFun hb (1, 1)
  change b 1 - b 1 + b 1 = carry (1, 1) at h₁
  have hc₁ : carry (1, 1) = 0 := by decide
  have hb₁ : b 1 = 0 := by simpa only [sub_self, zero_add, hc₁] using h₁
  have hs := congrFun hb (hS, hS)
  have hs₂ : hS * hS = 1 := by decide
  change b hS - b (hS * hS) + b hS = carry (hS, hS) at hs
  rw [hs₂, hb₁, sub_zero] at hs
  have hc : carry (hS, hS) = 1 := by decide
  rw [hc] at hs
  exact twice_ne_one (b hS) hs

/-- **The explicit primitive witnesses the doubled carry boundary.** Let
\(b(1)=0\), \(b(s)=1\); then \(d^1b=z+z\).

Source: derived here.
-/
def carryPrimitive : H → A := fun h => if h = 1 then 0 else 1

/-- **The displayed primitive has the actual differential.**
The equality \(d^1b=z+z\) holds as functions \(H^2\to A\).

Source: derived here.
-/
theorem carry_double_boundary :
    ((d₁₂ (Rep.res H.subtype A)).hom carryPrimitive) =
      (fun p => carry p + carry p) := by
  funext p
  rcases p with ⟨h, k⟩
  change carryPrimitive k - carryPrimitive (h * k) + carryPrimitive h = carry (h, k) + carry (h, k)
  have hfinite : ∀ h k : H,
      carryPrimitive k - carryPrimitive (h * k) + carryPrimitive h = carry (h, k) + carry (h, k) := by
    decide
  exact hfinite h k

/-- **The actual doubled carry cycle is a boundary.** Its class
satisfies \(\zeta+\zeta=0\).

Source: derived here.
-/
theorem zeta_double : zeta + zeta = 0 := by
  change H2π (Rep.res H.subtype A) carryCocycle + H2π (Rep.res H.subtype A) carryCocycle = 0
  rw [← map_add]
  apply (H2π_eq_zero_iff _).mpr
  exact ⟨carryPrimitive, carry_double_boundary⟩

/-- **The original Mackey term is the identity in every ordinary degree here.**
For \(t\in T\), \(J_t=H\), \(c_t=\iota_J\), and \(\psi_t=1\), so
\(\mathcal M_t^n=1_{H^n(H,A)}\).

Source: derived here.
-/
theorem mackey_term_identity_all (t : (T : Set G)) (n : ℕ) :
    (schreierMackeyTermNatTrans (H := H) (k := ℤ) H (t : G) n).app A =
      𝟙 (groupCohomology (Rep.res H.subtype A) n) := by
  let J := Subgroup.schreierStabilizer H H (t : G)
  have hc : Subgroup.schreierStabilizerConjHom H H (t : G) = J.subtype := by
    ext j
    exact conjugation_apply t j
  have hp : (schreierStabilizerCoefficient (H := H) A H (t : G)).hom.toLinearMap =
      (𝟙 (Rep.res J.subtype (Rep.res H.subtype A))).hom.toLinearMap := by
    ext x
    exact stabilizer_coefficient t x
  rw [schreierMackeyTermNatTrans_app, map_congr hc hp n, map_subtype_comp_cor]
  have hj : J.index = 1 := by rw [stabilizer_top t, Subgroup.index_top]
  rw [hj, one_smul]

/-- **The original parallel pair carries the nonidentity coefficient arrow.**
Let \(D\) be the diagram \((1_A,2\operatorname{id}_A)\).

Source: derived here.
-/
def coefficientDiagram : WalkingParallelPair ⥤ Rep ℤ G := parallelPair (𝟙 A) coefficientTwo

/-- **The existing coefficient gives a nonidentity diagram endomorphism.**
Its two components are both \(\theta=2\operatorname{id}_A\), commuting
with the identity and nonidentity arrows of \(D\).

Source: derived here.
-/
def coefficientDiagramMap : coefficientDiagram ⟶ coefficientDiagram :=
  parallelPairHomMk coefficientTwo coefficientTwo (by simp) rfl

/-- **The diagram endomorphism is genuinely nonzero and nonidentity.**
Its component \(\theta\) at the first object is the nonzero,
nonidentity coefficient map.

Source: derived here.
-/
theorem coefficientDiagramMap_nontrivial : coefficientDiagramMap ≠ 0 ∧
    coefficientDiagramMap ≠ 𝟙 coefficientDiagram := by
  constructor
  · intro h
    apply coefficientTwo_ne_zero
    exact congrArg (fun η => η.app WalkingParallelPair.zero) h
  · intro h
    apply coefficientTwo_ne_id
    exact congrArg (fun η => η.app WalkingParallelPair.zero) h

/-- **The coefficient map kills the nonzero degree-two class.**
The map \(H^2(\theta|_H)\) sends \(\zeta\ne0\) to zero, by the explicit primitive.

Source: derived here.
-/
theorem coefficient_two_zeta_zero :
    map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map coefficientTwo) 2 zeta = 0 := by
  change map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map coefficientTwo) 2
    (H2π (Rep.res H.subtype A) carryCocycle) = 0
  rw [H2π_comp_map_apply]
  apply (H2π_eq_zero_iff _).mpr
  refine ⟨carryPrimitive, ?_⟩
  funext p
  change ((d₁₂ (Rep.res H.subtype A)).hom carryPrimitive) p = coefficientTwo.hom (carry p)
  rw [carry_double_boundary, coefficientTwo_apply]

/-- **The actual parallel-pair coefficient square commutes with the full Mackey map.**
This is the arbitrary-diagram theorem on the original \(D,\theta\), in degree two.

Source: derived here.
-/
theorem coefficient_diagram_mackey_square (t : (T : Set G)) :
    whiskerRight coefficientDiagramMap (Rep.resFunctor H.subtype ⋙ functor ℤ H 2) ≫
        whiskerLeft coefficientDiagram (schreierMackeyTermNatTrans (H := H) H (t : G) 2) =
      whiskerLeft coefficientDiagram (schreierMackeyTermNatTrans H (t : G) 2) ≫
        whiskerRight coefficientDiagramMap (Rep.resFunctor H.subtype ⋙ functor ℤ H 2) :=
  schreierMackeyTermNatTrans_diagram coefficientDiagramMap H (t : G) 2

/-- **Both routes have computed values on the actual nonzero class.**
For every original representative \(t\),
\(H^2(\theta|_H)\mathcal M_t^2(\zeta)=
\mathcal M_t^2H^2(\theta|_H)(\zeta)=0\).

Source: derived here.
-/
theorem coefficient_diagram_class_routes (t : (T : Set G)) :
    map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map coefficientTwo) 2
        ((schreierMackeyTermNatTrans (H := H) H (t : G) 2).app A zeta) = 0 ∧
      (schreierMackeyTermNatTrans (H := H) H (t : G) 2).app A
        (map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map coefficientTwo) 2 zeta) = 0 := by
  rw [mackey_term_identity_all, coefficient_two_zeta_zero]
  constructor <;> rfl

end MackeyCoefficientDiagramZModFour
