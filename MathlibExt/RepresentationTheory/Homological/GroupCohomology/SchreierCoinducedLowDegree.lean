/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierTransferDegreeTwo
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexCorestriction

/-!
# **Schreier cochains in the native coinduced representation**

Let \(k\) be a commutative ring, \(A\) a \(k\)-linear representation of \(G\),
and \(T\) a right transversal for \(H\le G\). Write \(x=h_x t_x\) and
\(t g=a(t,g)r(t,g)\). The formulas
\[
\widetilde c(g)(x)=h_x c(a(t_x,g)),\qquad
\widetilde z(g_1,g_2)(x)=h_x z(a(t_x,g_1),a(r(t_x,g_1),g_2))
\]
are cochains with values in the existing coinduced representation. They preserve
one- and two-cocycles. For finite index the native coinduction counit has the
right-transversal formula \(f\mapsto\sum_{t\in T}t^{-1}f(t)\).

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory Rep

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}

/-- **Decomposition after right multiplication.** For \(x=h_x t_x\),
\(xg=h_xa(t_x,g)r(t_x,g)\).

Source: derived here.
-/
private theorem transversal_equiv_mul_right (T : H.RightTransversal) (x g : G) :
    T.2.equiv (x * g) =
      ((T.2.equiv x).1 * T.schreierFactor (T.2.equiv x).2 g,
        T.schreierRep (T.2.equiv x).2 g) := by
  calc
    T.2.equiv (x * g) =
        T.2.equiv (((T.2.equiv x).1 : G) * (((T.2.equiv x).2 : G) * g)) := by
      congr 1
      rw [← mul_assoc, T.2.equiv_fst_mul_equiv_snd]
    _ = _ := by
      rw [T.2.equiv_mul_left]
      rfl

/-- **A one-cochain with coinduced coefficients.** For \(c:H\to A\),
the native coinduced vector at \(g\in G\) has value
\(\widetilde c(g)(x)=h_x c(a(t_x,g))\), where \(x=h_x t_x\).

Source: derived here.
-/
def schreierCoinducedCochainOne (A : Rep k G) (T : H.RightTransversal)
    (f : H → A) (g : G) : coind H.subtype (res H.subtype A) := by
  refine ⟨fun x => A.ρ ((T.2.equiv x).1 : G)
    (f (T.schreierFactor (T.2.equiv x).2 g)), ?_⟩
  intro h x
  rw [T.2.equiv_mul_left]
  change A.ρ ((h : G) * ((T.2.equiv x).1 : G))
      (f (T.schreierFactor (T.2.equiv x).2 g)) =
    A.ρ (h : G) (A.ρ ((T.2.equiv x).1 : G)
      (f (T.schreierFactor (T.2.equiv x).2 g)))
  rw [map_mul, mul_apply_eq_comp]

/-- **The coinduced one-cochain reader.** At \(x=h_x t_x\), the value is
\(\widetilde c(g)(x)=h_x c(a(t_x,g))\).

Source: derived here.
-/
@[simp]
theorem schreierCoinducedCochainOne_apply (A : Rep k G) (T : H.RightTransversal)
    (f : H → A) (g x : G) :
    (schreierCoinducedCochainOne A T f g).1 x =
      A.ρ ((T.2.equiv x).1 : G) (f (T.schreierFactor (T.2.equiv x).2 g)) := rfl

/-- **Schreier lifting preserves one-cocycles.** If \(c\in Z^1(H,A|_H)\),
then \(\widetilde c\in Z^1(G,\operatorname{Coind}_H^G(A|_H))\).

Source: derived here.
-/
def schreierCoinducedCocycleOne (A : Rep k G) (T : H.RightTransversal)
    (f : cocycles₁ (res H.subtype A)) : cocycles₁ (coind H.subtype (res H.subtype A)) := by
  refine ⟨schreierCoinducedCochainOne A T f, ?_⟩
  rw [mem_cocycles₁_iff]
  intro g₁ g₂
  apply Subtype.ext
  funext x
  change A.ρ ((T.2.equiv x).1 : G)
      (f (T.schreierFactor (T.2.equiv x).2 (g₁ * g₂))) =
    A.ρ ((T.2.equiv (x * g₁)).1 : G)
        (f (T.schreierFactor (T.2.equiv (x * g₁)).2 g₂)) +
      A.ρ ((T.2.equiv x).1 : G) (f (T.schreierFactor (T.2.equiv x).2 g₁))
  rw [transversal_equiv_mul_right, T.schreierFactor_mul]
  have hf := (mem_cocycles₁_iff _).1 f.2
    (T.schreierFactor (T.2.equiv x).2 g₁)
    (T.schreierFactor (T.schreierRep (T.2.equiv x).2 g₁) g₂)
  rw [hf, map_add]
  change _ = A.ρ (((T.2.equiv x).1 : G) *
      (T.schreierFactor (T.2.equiv x).2 g₁ : G)) _ + _
  rw [map_mul, mul_apply_eq_comp]

/-- **A two-cochain with coinduced coefficients.** For \(z:H\times H\to A\),
\(\widetilde z(g_1,g_2)(x)=h_x z(a(t_x,g_1),a(r(t_x,g_1),g_2))\).

Source: derived here.
-/
def schreierCoinducedCochainTwo (A : Rep k G) (T : H.RightTransversal)
    (f : H × H → A) (g : G × G) : coind H.subtype (res H.subtype A) := by
  refine ⟨fun x => A.ρ ((T.2.equiv x).1 : G)
    (f (T.schreierFactor (T.2.equiv x).2 g.1,
      T.schreierFactor (T.schreierRep (T.2.equiv x).2 g.1) g.2)), ?_⟩
  intro h x
  rw [T.2.equiv_mul_left]
  change A.ρ ((h : G) * ((T.2.equiv x).1 : G)) _ =
    A.ρ (h : G) (A.ρ ((T.2.equiv x).1 : G) _)
  rw [map_mul, mul_apply_eq_comp]

/-- **The coinduced two-cochain reader.** The value at \(x=h_x t_x\) is
\(h_x z(a(t_x,g_1),a(r(t_x,g_1),g_2))\).

Source: derived here.
-/
@[simp]
theorem schreierCoinducedCochainTwo_apply (A : Rep k G) (T : H.RightTransversal)
    (f : H × H → A) (g₁ g₂ x : G) :
    (schreierCoinducedCochainTwo A T f (g₁, g₂)).1 x =
      A.ρ ((T.2.equiv x).1 : G)
        (f (T.schreierFactor (T.2.equiv x).2 g₁,
          T.schreierFactor (T.schreierRep (T.2.equiv x).2 g₁) g₂)) := rfl

/-- **Schreier lifting preserves two-cocycles.** If \(z\in Z^2(H,A|_H)\),
then \(\widetilde z\in Z^2(G,\operatorname{Coind}_H^G(A|_H))\).

Source: derived here.
-/
def schreierCoinducedCocycleTwo (A : Rep k G) (T : H.RightTransversal)
    (f : cocycles₂ (res H.subtype A)) : cocycles₂ (coind H.subtype (res H.subtype A)) := by
  refine ⟨schreierCoinducedCochainTwo A T f, ?_⟩
  rw [mem_cocycles₂_iff]
  intro g₁ g₂ g₃
  apply Subtype.ext
  funext x
  change A.ρ ((T.2.equiv (x * g₁)).1 : G)
      (f (T.schreierFactor (T.2.equiv (x * g₁)).2 g₂,
        T.schreierFactor (T.schreierRep (T.2.equiv (x * g₁)).2 g₂) g₃)) -
    A.ρ ((T.2.equiv x).1 : G)
      (f (T.schreierFactor (T.2.equiv x).2 (g₁ * g₂),
        T.schreierFactor (T.schreierRep (T.2.equiv x).2 (g₁ * g₂)) g₃)) +
    A.ρ ((T.2.equiv x).1 : G)
      (f (T.schreierFactor (T.2.equiv x).2 g₁,
        T.schreierFactor (T.schreierRep (T.2.equiv x).2 g₁) (g₂ * g₃))) -
    A.ρ ((T.2.equiv x).1 : G)
      (f (T.schreierFactor (T.2.equiv x).2 g₁,
        T.schreierFactor (T.schreierRep (T.2.equiv x).2 g₁) g₂)) = 0
  rw [transversal_equiv_mul_right, T.schreierFactor_mul, T.schreierRep_mul,
    T.schreierFactor_mul]
  have hf := (mem_cocycles₂_iff _).1 f.2
    (T.schreierFactor (T.2.equiv x).2 g₁)
    (T.schreierFactor (T.schreierRep (T.2.equiv x).2 g₁) g₂)
    (T.schreierFactor (T.schreierRep (T.schreierRep (T.2.equiv x).2 g₁) g₂) g₃)
  simpa only [map_sub, map_add, map_zero, map_mul, mul_apply_eq_comp] using
    congrArg (A.ρ ((T.2.equiv x).1 : G)) hf

/-- **The weighted coinduced reader depends only on a right coset.** For
\(f\in\operatorname{Coind}_H^G(A|_H)\) and \(Hx=Hy\),
\(x^{-1}f(x)=y^{-1}f(y)\).

Source: derived here.
-/
theorem coinducedWeightedRead_eq (A : Rep k G)
    (f : coind H.subtype (res H.subtype A)) (x y : G)
    (h : (Quotient.mk'' x : Quotient (QuotientGroup.rightRel H)) = Quotient.mk'' y) :
    A.ρ x⁻¹ (f.1 x) = A.ρ y⁻¹ (f.1 y) := by
  let a : H := ⟨x * y⁻¹, (QuotientGroup.rightRel_apply).1 (Quotient.exact' h)⟩
  have ha : (a : G) * y = x := by dsimp [a]; group
  have hf := f.2 a y
  rw [ha] at hf
  change f.1 x = A.ρ (a : G) (f.1 y) at hf
  rw [hf, ← mul_apply_eq_comp, ← map_mul]
  congr 1
  dsimp [a]
  group

/-- **Inner conjugation changes a one-cocycle by a boundary.** For a
\(k\)-linear representation \(B\) of \(H\), \(c\in Z^1(H,B)\), and
\(a,h\in H\),
\[
a^{-1}c(aha^{-1})=c(h)+h c(a^{-1})-c(a^{-1}).
\]
The correction is the degree-zero coboundary of \(c(a^{-1})\).

Source: derived here.
-/
theorem cocycleOne_inner_conjugation (B : Rep k H) (f : cocycles₁ B) (a h : H) :
    B.ρ a⁻¹ (f (a * h * a⁻¹)) =
      f h + (B.ρ h (f a⁻¹) - f a⁻¹) := by
  have hf := (mem_cocycles₁_iff _).1 f.2
  have hz : f 1 = 0 := by
    have hi := hf 1 1
    simp only [mul_one, map_one, one_apply_eq_self] at hi
    exact (add_eq_left).1 hi.symm
  have hi : f a⁻¹ + B.ρ a⁻¹ (f a) = 0 := by
    calc
      f a⁻¹ + B.ρ a⁻¹ (f a) =
          B.ρ a⁻¹ (B.ρ a (f a⁻¹) + f a) := by
        rw [map_add, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
          map_one, one_apply_eq_self]
      _ = B.ρ a⁻¹ (f (a * a⁻¹)) := congrArg (B.ρ a⁻¹) (hf a a⁻¹).symm
      _ = 0 := by rw [mul_inv_cancel, hz, map_zero]
  apply sub_eq_zero.1
  calc
    B.ρ a⁻¹ (f (a * h * a⁻¹)) -
        (f h + (B.ρ h (f a⁻¹) - f a⁻¹)) =
        B.ρ a⁻¹ (f a) + f a⁻¹ := by
      rw [mul_assoc, hf a (h * a⁻¹), hf h a⁻¹, map_add, map_add,
        ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
        one_apply_eq_self]
      abel
    _ = 0 := by simpa only [add_comm] using hi

/-- **Inner conjugation changes a two-cocycle by a boundary.** For
\(z\in Z^2(H,B)\) and \(a\in H\), put
\(b(h)=a^{-1}(z(aha^{-1},a)-z(a,h))\). Then
\[
a^{-1}z(ah_1a^{-1},ah_2a^{-1})-z(h_1,h_2)=d^1b(h_1,h_2).
\]
This identity uses the three ordinary two-cocycle equations and requires
no normalization of \(z\).

Source: derived here.
-/
theorem cocycleTwo_inner_conjugation (B : Rep k H) (f : cocycles₂ B)
    (a h₁ h₂ : H) :
    B.ρ a⁻¹ (f (a * h₁ * a⁻¹, a * h₂ * a⁻¹)) - f (h₁, h₂) =
      (d₁₂ B).hom (fun h =>
        B.ρ a⁻¹ (f (a * h * a⁻¹, a) - f (a, h))) (h₁, h₂) := by
  have hf := (mem_cocycles₂_iff _).1 f.2
  have h₁₂ := hf (a * h₁ * a⁻¹) (a * h₂ * a⁻¹) a
  have h₁a := hf (a * h₁ * a⁻¹) a h₂
  have hah := hf a h₁ h₂
  have hprod : (a * h₁ * a⁻¹) * (a * h₂ * a⁻¹) =
      a * (h₁ * h₂) * a⁻¹ := by group
  have hright : (a * h₂ * a⁻¹) * a = a * h₂ := by group
  have hleft : (a * h₁ * a⁻¹) * a = a * h₁ := by group
  rw [hprod, hright] at h₁₂
  rw [hleft] at h₁a
  have hact (x : B) :
      B.ρ a⁻¹ (B.ρ (a * h₁ * a⁻¹) x) = B.ρ h₁ (B.ρ a⁻¹ x) := by
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
    congr 1
    group
  change B.ρ a⁻¹ (f (a * h₁ * a⁻¹, a * h₂ * a⁻¹)) - f (h₁, h₂) =
    B.ρ h₁ (B.ρ a⁻¹ (f (a * h₂ * a⁻¹, a) - f (a, h₂))) -
      B.ρ a⁻¹ (f (a * (h₁ * h₂) * a⁻¹, a) - f (a, h₁ * h₂)) +
      B.ρ a⁻¹ (f (a * h₁ * a⁻¹, a) - f (a, h₁))
  apply sub_eq_zero.1
  calc
    (B.ρ a⁻¹ (f (a * h₁ * a⁻¹, a * h₂ * a⁻¹)) - f (h₁, h₂)) -
        (B.ρ h₁ (B.ρ a⁻¹ (f (a * h₂ * a⁻¹, a) - f (a, h₂))) -
          B.ρ a⁻¹ (f (a * (h₁ * h₂) * a⁻¹, a) - f (a, h₁ * h₂)) +
          B.ρ a⁻¹ (f (a * h₁ * a⁻¹, a) - f (a, h₁))) =
        -(B.ρ a⁻¹
          ((B.ρ (a * h₁ * a⁻¹) (f (a * h₂ * a⁻¹, a)) -
            f (a * (h₁ * h₂) * a⁻¹, a) +
            f (a * h₁ * a⁻¹, a * h₂) -
            f (a * h₁ * a⁻¹, a * h₂ * a⁻¹)) -
          (B.ρ (a * h₁ * a⁻¹) (f (a, h₂)) - f (a * h₁, h₂) +
            f (a * h₁ * a⁻¹, a * h₂) - f (a * h₁ * a⁻¹, a)) +
          (B.ρ a (f (h₁, h₂)) - f (a * h₁, h₂) +
            f (a, h₁ * h₂) - f (a, h₁)))) := by
      simp only [map_sub, map_add, hact, ← mul_apply_eq_comp,
        ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
      abel
    _ = 0 := by rw [h₁₂, h₁a, hah, sub_self, zero_add, map_zero, neg_zero]

section FiniteIndex
variable [H.FiniteIndex] [DecidableRel (QuotientGroup.rightRel H)]
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- **The native coinduction counit is the transversal trace.** For a finite-index
subgroup \(H\), right transversal \(T\), and coinduced vector \(f\),
\(\varepsilon(f)=\sum_{t\in T}t^{-1}f(t)\).

Source: derived here.
-/
theorem coindResCounit_apply_rightTransversal (A : Rep k G) (T : H.RightTransversal)
    (f : coind H.subtype (res H.subtype A)) :
    letI : Fintype (T : Set G) := @Fintype.ofFinite (T : Set G) (T.2.finite_right)
    ((coindResAdjunction k H).counit.app A).hom f =
      ∑ t : (T : Set G), A.ρ (t : G)⁻¹ (f.1 t) := by
  classical
  letI : Fintype (T : Set G) := @Fintype.ofFinite (T : Set G) (T.2.finite_right)
  have hq : ((coindResAdjunction k H).counit.app A).hom f =
      ∑ q : Quotient (QuotientGroup.rightRel H), A.ρ q.out⁻¹ (f.1 q.out) := by
    simp only [coindResAdjunction_counit_app, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply]
    change ((indResAdjunction k H.subtype).counit.app A).hom
      (coindToInd (res H.subtype A) f) = _
    rw [coindToInd_apply, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    conv_lhs => rw [← Quotient.out_eq q]
    simp only [Quotient.liftOn_mk]
    simp [indResAdjunction, indResHomEquiv]
  rw [hq]
  refine Fintype.sum_equiv T.2.rightQuotientEquiv _ _ fun q => ?_
  exact coinducedWeightedRead_eq A f q.out (T.2.rightQuotientEquiv q)
    ((Quotient.out_eq q).trans (T.2.mk''_rightQuotientEquiv q).symm)

/-- **The identity coset representative.** If \(1=h_0t_0\) is the
transversal decomposition, then \(t_0=h_0^{-1}\in H\).

Source: derived here.
-/
private theorem identity_transversal_value (T : H.RightTransversal) :
    ((T.2.equiv (1 : G)).2 : G) = ((T.2.equiv (1 : G)).1 : G)⁻¹ := by
  have h := T.2.equiv_fst_mul_equiv_snd (1 : G)
  calc
    ((T.2.equiv (1 : G)).2 : G) =
        ((T.2.equiv (1 : G)).1 : G)⁻¹ *
          (((T.2.equiv (1 : G)).1 : G) * ((T.2.equiv (1 : G)).2 : G)) := by
      group
    _ = _ := by rw [h, mul_one]

/-- **Schreier factors in the identity coset.** Put \(a=h_0^{-1}=t_0\).
For \(h\in H\), the decomposition of \(t_0h\) has factor \(aha^{-1}\)
and representative \(t_0\).

Source: derived here.
-/
private theorem identity_transversal_step (T : H.RightTransversal) (h : H) :
    let a : H := (T.2.equiv (1 : G)).1⁻¹
    (T.schreierFactor (T.2.equiv (1 : G)).2 h,
      T.schreierRep (T.2.equiv (1 : G)).2 h) =
      (a * h * a⁻¹, (T.2.equiv (1 : G)).2) := by
  dsimp only
  apply T.2.1
  rw [T.schreierFactor_mul_schreierRep]
  change ((T.2.equiv (1 : G)).2 : G) * (h : G) =
    ((((T.2.equiv (1 : G)).1⁻¹ * h * ((T.2.equiv (1 : G)).1⁻¹)⁻¹ : H) : G)) *
      ((T.2.equiv (1 : G)).2 : G)
  rw [identity_transversal_value]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  group

/-- **Shapiro recovers the original one-cocycle class.** The class of the
Schreier coinduced cocycle maps to \([c]\in H^1(H,A|_H)\) under the
native Shapiro isomorphism.

Source: derived here.
-/
theorem coindIso_schreierCocycleOne (A : Rep k G) (T : H.RightTransversal)
    (f : cocycles₁ (res H.subtype A)) :
    (coindIso (res H.subtype A) 1).hom
      (H1π (coind H.subtype (res H.subtype A)) (schreierCoinducedCocycleOne A T f)) =
        H1π (res H.subtype A) f := by
  let B := res H.subtype A
  let z := schreierCoinducedCocycleOne A T f
  let ε := (resCoindAdjunction k H.subtype).counit.app B
  rw [coindIso_hom_eq]
  have hmap := congrArg (fun m => m z)
    (H1π_comp_map (f := H.subtype) (φ := ε))
  simp only [ConcreteCategory.comp_apply] at hmap
  rw [hmap]
  apply (H1π_eq_iff _ _).2
  let a : H := (T.2.equiv (1 : G)).1⁻¹
  refine ⟨f a⁻¹, ?_⟩
  funext h
  simp only [coe_mapCocycles₁]
  change B.ρ h (f a⁻¹) - f a⁻¹ =
    A.ρ ((T.2.equiv (1 : G)).1 : G)
      (f (T.schreierFactor (T.2.equiv (1 : G)).2 h)) - f h
  have hs := congrArg Prod.fst (identity_transversal_step T h)
  change T.schreierFactor (T.2.equiv (1 : G)).2 h = a * h * a⁻¹ at hs
  rw [hs]
  change B.ρ h (f a⁻¹) - f a⁻¹ = B.ρ a⁻¹ (f (a * h * a⁻¹)) - f h
  rw [cocycleOne_inner_conjugation]
  abel

/-- **Shapiro recovers the original two-cocycle class.** The native
Shapiro isomorphism sends the class of the Schreier coinduced cocycle
to \([z]\in H^2(H,A|_H)\).

Source: derived here.
-/
theorem coindIso_schreierCocycleTwo (A : Rep k G) (T : H.RightTransversal)
    (f : cocycles₂ (res H.subtype A)) :
    (coindIso (res H.subtype A) 2).hom
      (H2π (coind H.subtype (res H.subtype A)) (schreierCoinducedCocycleTwo A T f)) =
        H2π (res H.subtype A) f := by
  let B := res H.subtype A
  let z := schreierCoinducedCocycleTwo A T f
  let ε := (resCoindAdjunction k H.subtype).counit.app B
  rw [coindIso_hom_eq]
  have hmap := congrArg (fun m => m z)
    (H2π_comp_map (f := H.subtype) (φ := ε))
  simp only [ConcreteCategory.comp_apply] at hmap
  rw [hmap]
  apply (H2π_eq_iff _ _).2
  let a : H := (T.2.equiv (1 : G)).1⁻¹
  refine ⟨fun h => B.ρ a⁻¹ (f (a * h * a⁻¹, a) - f (a, h)), ?_⟩
  funext h
  rcases h with ⟨h₁, h₂⟩
  simp only [coe_mapCocycles₂]
  change (d₁₂ B).hom
      (fun h => B.ρ a⁻¹ (f (a * h * a⁻¹, a) - f (a, h))) (h₁, h₂) =
    A.ρ ((T.2.equiv (1 : G)).1 : G)
      (f (T.schreierFactor (T.2.equiv (1 : G)).2 h₁,
        T.schreierFactor (T.schreierRep (T.2.equiv (1 : G)).2 h₁) h₂)) - f (h₁, h₂)
  have h₁s := identity_transversal_step T h₁
  have h₂s := identity_transversal_step T h₂
  rw [congrArg Prod.fst h₁s, congrArg Prod.snd h₁s, congrArg Prod.fst h₂s]
  change (d₁₂ B).hom
      (fun h => B.ρ a⁻¹ (f (a * h * a⁻¹, a) - f (a, h))) (h₁, h₂) =
    B.ρ a⁻¹ (f (a * h₁ * a⁻¹, a * h₂ * a⁻¹)) - f (h₁, h₂)
  exact (cocycleTwo_inner_conjugation B f a h₁ h₂).symm

/-- **The native corestriction has the degree-one Schreier formula.**
For \(c\in Z^1(H,A|_H)\),
\(\operatorname{cor}_H^G([c])=[L_T^1(c)]\).

Source: derived here.
-/
theorem cor_H1π_rightTransversal (A : Rep k G) (T : H.RightTransversal)
    (f : cocycles₁ (res H.subtype A)) :
    cor H A 1 (H1π (res H.subtype A) f) = H1π A (corestrictionCocyclesOne A T f) := by
  let z := schreierCoinducedCocycleOne A T f
  have hi : (coindIso (res H.subtype A) 1).inv (H1π (res H.subtype A) f) =
      H1π (coind H.subtype (res H.subtype A)) z := by
    rw [← coindIso_schreierCocycleOne A T f, Iso.hom_inv_id_apply]
  rw [cor, ConcreteCategory.comp_apply, hi]
  have hmap := congrArg (fun m => m z)
    (H1π_comp_map (f := MonoidHom.id G) (φ := (coindResAdjunction k H).counit.app A))
  simp only [ConcreteCategory.comp_apply] at hmap
  rw [hmap]
  congr 1
  apply cocycles₁_ext
  intro g
  simp only [coe_mapCocycles₁, coe_corestrictionCocyclesOne]
  change ((coindResAdjunction k H).counit.app A).hom
      (schreierCoinducedCochainOne A T f g) = corestrictionCochainOne A T f g
  rw [coindResCounit_apply_rightTransversal, corestrictionCochainOne_apply]
  apply Finset.sum_congr rfl
  intro t _
  have ht : T.2.equiv (t : G) = (1, t) := by
    simpa only [T.2.equiv_symm_apply, Subgroup.coe_one, one_mul] using
      T.2.equiv.apply_symm_apply (1, t)
  rw [schreierCoinducedCochainOne_apply, ht, Subgroup.coe_one, map_one,
    one_apply_eq_self]

/-- **The native corestriction has the degree-two Schreier formula.**
For \(z\in Z^2(H,A|_H)\),
\(\operatorname{cor}_H^G([z])=[L_T^2(z)]\).

Source: derived here.
-/
theorem cor_H2π_rightTransversal (A : Rep k G) (T : H.RightTransversal)
    (f : cocycles₂ (res H.subtype A)) :
    cor H A 2 (H2π (res H.subtype A) f) = H2π A (corestrictionCocyclesTwo A T f) := by
  let z := schreierCoinducedCocycleTwo A T f
  have hi : (coindIso (res H.subtype A) 2).inv (H2π (res H.subtype A) f) =
      H2π (coind H.subtype (res H.subtype A)) z := by
    rw [← coindIso_schreierCocycleTwo A T f, Iso.hom_inv_id_apply]
  rw [cor, ConcreteCategory.comp_apply, hi]
  have hmap := congrArg (fun m => m z)
    (H2π_comp_map (f := MonoidHom.id G) (φ := (coindResAdjunction k H).counit.app A))
  simp only [ConcreteCategory.comp_apply] at hmap
  rw [hmap]
  congr 1
  apply cocycles₂_ext
  intro g₁ g₂
  simp only [coe_mapCocycles₂, coe_corestrictionCocyclesTwo]
  change ((coindResAdjunction k H).counit.app A).hom
      (schreierCoinducedCochainTwo A T f (g₁, g₂)) = corestrictionCochainTwo A T f (g₁, g₂)
  rw [coindResCounit_apply_rightTransversal, corestrictionCochainTwo_apply]
  apply Finset.sum_congr rfl
  intro t _
  have ht : T.2.equiv (t : G) = (1, t) := by
    simpa only [T.2.equiv_symm_apply, Subgroup.coe_one, one_mul] using
      T.2.equiv.apply_symm_apply (1, t)
  rw [schreierCoinducedCochainTwo_apply, ht, Subgroup.coe_one, map_one,
    one_apply_eq_self]

/-- **The formula-induced degree-one map is the native corestriction.**
The linear maps \(\overline L_T^1\) and \(\operatorname{cor}_H^G\)
agree on all of \(H^1(H,A|_H)\).

Source: derived here.
-/
theorem corestrictionH1OfRightTransversal_eq_cor (A : Rep k G) (T : H.RightTransversal) :
    corestrictionH1OfRightTransversal A T = (cor H A 1).hom := by
  apply LinearMap.ext
  intro x
  refine H1_induction_on x fun f => ?_
  rw [corestrictionH1OfRightTransversal_H1π, cor_H1π_rightTransversal]

/-- **The formula-induced degree-two map is the native corestriction.**
The linear maps \(\overline L_T^2\) and \(\operatorname{cor}_H^G\)
agree on all of \(H^2(H,A|_H)\).

Source: derived here.
-/
theorem corestrictionH2OfRightTransversal_eq_cor (A : Rep k G) (T : H.RightTransversal) :
    corestrictionH2OfRightTransversal A T = (cor H A 2).hom := by
  apply LinearMap.ext
  intro x
  refine H2_induction_on x fun f => ?_
  rw [corestrictionH2OfRightTransversal_H2π, cor_H2π_rightTransversal]

end FiniteIndex
end groupCohomology
