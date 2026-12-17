/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierOrbitCohomology
public import MathlibExtTest.RepresentationTheory.SchreierCoefficientTwo

/-!
# **A nonzero \(C_4\) Mackey class and a nonidentity coefficient square**

Use the original model \(G=C_4\), \(H=C_2\), \(T=\{1,u\}\), and the trivial
\(\mathbb Z\)-representation \(A=\mathbb Z/4\). Restrict the representative
action to \(K=H\). The two orbits are singletons and each orbit map
on \(H^1(H,A)\) is the identity. The original character class \(\epsilon\)
is nonzero and satisfies \(2\epsilon=0\). Its global transfer is
nonzero, but restriction back to \(H\) is zero. The original coefficient
map \(2\operatorname{id}_A\) is nonzero and nonidentity and commutes with
each orbit contribution.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory groupCohomology MulOpposite
open SchreierOrderFour SchreierOrderFourTransfer SchreierCoefficientTwo

namespace SchreierMackeyOrderFour

/-- **Right coset equivalence in the original finite model is decidable.**
For \(g_1,g_2\in C_4\), whether \(Hg_1=Hg_2\) is a proposition
with a decision in classical logic.

Source: derived here.
-/
noncomputable local instance : DecidableRel (QuotientGroup.rightRel H) := Classical.decRel _

attribute [local instance] groupCohomology.schreierOrbitTransversalFintype
  groupCohomology.schreierOrbitQuotientFintype groupCohomology.schreierOrbitFintype

/-- **The subgroup action fixes every original representative.** Since
\(C_4\) is commutative, \(th=ht\) and \(r_T(t,h)=t\) for \(h\in H\).

Source: derived here.
-/
theorem representative_fixed (t : (T : Set G)) (h : H) :
    T.schreierRep t (h : G) = t :=
  congrArg Prod.snd (T.schreierStep_eq_of_mul_eq t t (h : G) h (mul_comm _ _))

/-- **The original factor is the subgroup element itself.** In the same
decomposition, \(a_T(t,h)=h\).

Source: derived here.
-/
theorem factor_self (t : (T : Set G)) (h : H) : T.schreierFactor t (h : G) = h :=
  congrArg Prod.fst (T.schreierStep_eq_of_mul_eq t t (h : G) h (mul_comm _ _))

/-- **Every orbit is the original singleton.** For \(s,t\in T\),
\(s\in[ t ].\operatorname{orbit}\) if and only if \(s=t\).

Source: derived here.
-/
theorem orbit_mem_iff (t s : (T : Set G)) :
    s ∈ (Quotient.mk'' t : MulAction.orbitRel.Quotient Hᵐᵒᵖ (T : Set G)).orbit ↔ s = t := by
  rw [MulAction.orbitRel.Quotient.orbit_mk, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    have hfix : g • t = t := representative_fixed t g.unop
    exact hg.symm.trans hfix
  · intro hs
    subst s
    exact ⟨1, one_smul _ _⟩

/-- **The singleton has its original representative as its only element.**
For \(t\in T\), the subtype \([t].\operatorname{orbit}\) has unique point \(t\).

Source: derived here.
-/
private def singletonOrbitUnique (t : (T : Set G)) :
    Unique (Quotient.mk'' t : MulAction.orbitRel.Quotient Hᵐᵒᵖ (T : Set G)).orbit where
  default := ⟨t, (orbit_mem_iff t t).mpr rfl⟩
  uniq s := Subtype.ext ((orbit_mem_iff t s).mp s.property)

/-- **Each orbit norm is the identity coefficient map.** In the trivial
representation, \(N_{[t]}(x)=\rho(t^{-1})x=x\).

Source: derived here.
-/
theorem orbit_norm (t : (T : Set G)) (x : A) :
    schreierOrbitZero A H T (Quotient.mk'' t) x = x := by
  letI := singletonOrbitUnique t
  rw [schreierOrbitZero_apply, Fintype.sum_unique]
  rfl

/-- **Each orbit one-cochain is the original cochain.** For \(f:H\to A\),
\(L^1_{[t]}(f)(h)=f(h)\) because \(a_T(t,h)=h\).

Source: derived here.
-/
theorem orbit_one (t : (T : Set G)) (f : H → A) (h : H) :
    schreierOrbitCochainOne A H T (Quotient.mk'' t) f h = f h := by
  letI := singletonOrbitUnique t
  rw [schreierOrbitCochainOne_apply, Fintype.sum_unique]
  change A.ρ (t : G)⁻¹ (f (T.schreierFactor t (h : G))) = f h
  rw [factor_self]
  rfl

/-- **Both factors of an orbit binary cochain are unchanged.** For
\(f:H^2\to A\), \(L^2_{[t]}(f)(h_1,h_2)=f(h_1,h_2)\).

Source: derived here.
-/
theorem orbit_two (t : (T : Set G)) (f : H × H → A) (h₁ h₂ : H) :
    schreierOrbitCochainTwo A H T (Quotient.mk'' t) f (h₁, h₂) = f (h₁, h₂) := by
  letI := singletonOrbitUnique t
  rw [schreierOrbitCochainTwo_apply, Fintype.sum_unique]
  change A.ρ (t : G)⁻¹
    (f (T.schreierFactor t (h₁ : G),
      T.schreierFactor (T.schreierRep t (h₁ : G)) (h₂ : G))) = f (h₁, h₂)
  rw [factor_self, representative_fixed, factor_self]
  rfl

/-- **The orbit short-complex map is the identity.** All three components give
\(\mathcal T^1_{[t]}=\operatorname{id}_{\operatorname{sc}^1(A|_H)}\).

Source: derived here.
-/
theorem orbit_shortComplex_identity (t : (T : Set G)) :
    schreierOrbitShortComplexH1 A H T (Quotient.mk'' t) =
      𝟙 (shortComplexH1 (Rep.res H.subtype A)) := by
  apply ShortComplex.Hom.ext
  · ext x
    exact orbit_norm t x
  · ext f h
    exact orbit_one t f h
  · ext f p
    exact orbit_two t f p.1 p.2

/-- **The orbit map on first cohomology is the identity.** For
each original representative \(t\), \(M^1_{[t]}=\operatorname{id}_{H^1(H,A)}\).

Source: derived here.
-/
theorem orbit_H1_identity (t : (T : Set G)) :
    schreierOrbitH1 A H T (Quotient.mk'' t) = 𝟙 (H1 (Rep.res H.subtype A)) := by
  rw [schreierOrbitH1, orbit_shortComplex_identity, ShortComplex.leftHomologyMap'_id,
    Category.id_comp, Iso.hom_inv_id]

/-- **The original subgroup character supplies an class.** Let
\(\epsilon=\pi^1_H(\chi)\), where \(\chi(s)=2\in\mathbb Z/4\).

Source: derived here.
-/
def epsilon : H1 (Rep.res H.subtype A) := H1π (Rep.res H.subtype A) characterCocycle

/-- **The source class is nonzero.** The existing transferred class is
nonzero; therefore its original source \(\epsilon\) is nonzero as well.

Source: derived here.
-/
theorem epsilon_ne_zero : epsilon ≠ 0 := by
  intro h
  apply transferred_class_ne_zero
  change corestrictionH1OfRightTransversal A T epsilon = 0
  rw [h, map_zero]

/-- **The character is killed by doubling.** Its values are zero
and two, so \(\chi+\chi=0\) as a subgroup cocycle.

Source: derived here.
-/
theorem character_double : characterCocycle + characterCocycle = 0 := by
  apply Subtype.ext
  funext h
  change character h + character h = 0
  by_cases hh : (h : G) = 1
  · simp only [character, if_pos hh, add_zero]
  · simp only [character, if_neg hh]
    decide

/-- **The nonzero class has order two.** The quotient map gives
\(\epsilon+\epsilon=\pi^1_H(\chi+\chi)=0\).

Source: derived here.
-/
theorem epsilon_double : epsilon + epsilon = 0 := by
  change H1π (Rep.res H.subtype A) characterCocycle +
    H1π (Rep.res H.subtype A) characterCocycle = 0
  rw [← map_add, character_double, map_zero]

/-- **Both original orbit contributions preserve the same nonzero class.**
For every \(t\in T\), \(M^1_{[t]}(\epsilon)=\epsilon\ne0\).

Source: derived here.
-/
theorem orbit_class (t : (T : Set G)) :
    schreierOrbitH1 A H T (Quotient.mk'' t) epsilon = epsilon := by
  rw [orbit_H1_identity]
  rfl

/-- **The two concrete contributions are nonzero individually.**
Their values on \(\epsilon\) at \([1]\) and \([u]\) are nonzero.

Source: derived here.
-/
theorem two_orbit_classes_nonzero :
    schreierOrbitH1 A H T (Quotient.mk'' tOne) epsilon ≠ 0 ∧
      schreierOrbitH1 A H T (Quotient.mk'' tU) epsilon ≠ 0 := by
  rw [orbit_class, orbit_class]
  exact ⟨epsilon_ne_zero, epsilon_ne_zero⟩

/-- **The two nonzero contributions cancel.** The order-two class
satisfies \(M^1_{[1]}(\epsilon)+M^1_{[u]}(\epsilon)=0\).

Source: derived here.
-/
theorem two_orbit_classes_sum_zero :
    schreierOrbitH1 A H T (Quotient.mk'' tOne) epsilon +
      schreierOrbitH1 A H T (Quotient.mk'' tU) epsilon = 0 := by
  rw [orbit_class, orbit_class, epsilon_double]

/-- **The original global transfer remains nonzero.** The existing cor comparison gives
\(\operatorname{cor}_H^G(\epsilon)\ne0\).

Source: derived here.
-/
theorem global_cor_nonzero : cor H A 1 epsilon ≠ 0 := by
  simpa only [corestrictionH1OfRightTransversal_eq_cor] using transferred_class_ne_zero

/-- **The original transfer cochain restricts to zero on the subgroup.**
For every \(h\in H\), its two original terms are \(\chi(h)+\chi(h)=0\).

Source: derived here.
-/
theorem restricted_transfer_character_zero (h : H) :
    corestrictionCochainOne A T character (h : G) = 0 := by
  rw [corestrictionCochainOne_apply, SchreierOrderFourTransfer.transversal_univ,
    Finset.sum_insert (by decide), Finset.sum_singleton, factor_self, factor_self]
  change character h + character h = 0
  exact congrFun (congrArg Subtype.val character_double) h

/-- **The restricted transfer cycle is the zero cycle.**
The map \(Z^1(G,A)\to Z^1(H,A)\) sends the original transferred
character to zero, by its underlying cochain values.

Source: derived here.
-/
theorem restricted_cycles_zero :
    mapCocycles₁ H.subtype (𝟙 (Rep.res H.subtype A))
        (corestrictionCocyclesOne A T characterCocycle) = 0 := by
  apply Subtype.ext
  funext h
  change corestrictionCochainOne A T character (h : G) = 0
  exact restricted_transfer_character_zero h

/-- **The nonzero global class has zero restriction.** The composite satisfies
\(\operatorname{res}_H^G(\operatorname{cor}_H^G\epsilon)=0\).
This is the cancellation of the two individually nonzero orbit contributions.

Source: derived here.
-/
theorem global_cor_restricted_zero :
    map H.subtype (𝟙 (Rep.res H.subtype A)) 1 (cor H A 1 epsilon) = 0 := by
  change map H.subtype (𝟙 (Rep.res H.subtype A)) 1
    (cor H A 1 (H1π (Rep.res H.subtype A) characterCocycle)) = 0
  rw [cor_H1π_rightTransversal A T characterCocycle, H1π_comp_map_apply,
    restricted_cycles_zero, map_zero]

/-- **A nonidentity coefficient map commutes with each orbit map.**
For the original \(\phi=2\operatorname{id}_A\),
\(H^1(\phi|_H);M^1_{[t]}=M^1_{[t]};H^1(\phi|_H)\).
The coefficient is the nonzero, nonidentity map.

Source: derived here.
-/
theorem coefficient_two_orbit_square (t : (T : Set G)) :
    map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map coefficientTwo) 1 ≫
        schreierOrbitH1 A H T (Quotient.mk'' t) =
      schreierOrbitH1 A H T (Quotient.mk'' t) ≫
        map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map coefficientTwo) 1 :=
  schreierOrbitH1_coefficient coefficientTwo H T _

/-- **The original zero divisor is seen by the orbit norm square.** At
\(x=1\), both routes through \(\phi=2\operatorname{id}_A\) give two.

Source: derived here.
-/
theorem coefficient_two_norm_routes (t : (T : Set G)) :
    coefficientTwo.hom (schreierOrbitZero A H T (Quotient.mk'' t) (1 : A)) = 2 ∧
      schreierOrbitZero A H T (Quotient.mk'' t) (coefficientTwo.hom (1 : A)) = 2 := by
  simp only [orbit_norm, coefficientTwo_apply]
  constructor <;> decide

/-- **The same nonidentity coefficient kills the original subgroup cycle.**
For \(\phi=2\operatorname{id}_A\), \(Z^1(\phi|_H)(\chi)=\chi+\chi=0\).

Source: derived here.
-/
theorem coefficient_two_character_zero :
    mapCocycles₁ (MonoidHom.id H) ((Rep.resFunctor H.subtype).map coefficientTwo)
      characterCocycle = 0 := by
  apply Subtype.ext
  funext h
  change coefficientTwo.hom (character h) = 0
  rw [coefficientTwo_apply]
  exact congrFun (congrArg Subtype.val character_double) h

/-- **The coefficient map kills the nonzero class.**
The class projection gives \(H^1(\phi|_H)(\epsilon)=0\) for
the nonzero, nonidentity coefficient \(\phi\).

Source: derived here.
-/
theorem coefficient_two_epsilon_zero :
    map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map coefficientTwo) 1 epsilon = 0 := by
  change map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map coefficientTwo) 1
    (H1π (Rep.res H.subtype A) characterCocycle) = 0
  rw [H1π_comp_map_apply, coefficient_two_character_zero, map_zero]

/-- **Both routes in the orbit coefficient square are computed.**
On \(\epsilon\ne0\), \(H^1(\phi|_H)M^1_{[t]}\) and
\(M^1_{[t]}H^1(\phi|_H)\) are both zero.

Source: derived here.
-/
theorem coefficient_two_class_routes (t : (T : Set G)) :
    map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map coefficientTwo) 1
        (schreierOrbitH1 A H T (Quotient.mk'' t) epsilon) = 0 ∧
      schreierOrbitH1 A H T (Quotient.mk'' t)
        (map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map coefficientTwo) 1 epsilon) = 0 := by
  rw [orbit_class, coefficient_two_epsilon_zero, orbit_H1_identity]
  constructor <;> rfl

end SchreierMackeyOrderFour
