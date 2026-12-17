/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.AveragingCoefficientDetection
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteGroupCharacterCohomology

/-!
# **A nontrivial rational representation and its two coefficient projectors**

Let \(G=C_2\) and \(A=\mathbf Q[G]\) with its original left regular action. The element
\(\tau\ne1\) exchanges the two basis vectors. The coefficient endomorphism
\(P=\tfrac12N_A\) is a nonzero, nonidentity projector; it is not an isomorphism of
representations, but it induces a quasi-isomorphism of the original cochains.
The nonzero complement \(1-P\) acts by zero on \(H^n(G,A)\) in every degree.
The averaged basis class is nonzero in \(H^0(G,A)\), and all positive degrees vanish.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Limits groupCohomology
open scoped BigOperators

namespace RationalRegularAveraging

/-- **The actual order-two group.** The multiplicative form of \(\mathbf Z/2\mathbf Z\)
is \(G=C_2\).

Source: derived here. -/
abbrev G := Multiplicative (ZMod 2)

/-- **The nonidentity element.** The element \(\tau=\operatorname{ofAdd}(1)\) generates \(G\).

Source: derived here. -/
def τ : G := Multiplicative.ofAdd 1

/-- **The group has two elements.** The native finite cardinality satisfies \(|G|=2\).

Source: derived here. -/
theorem card_group : Fintype.card G = 2 := by decide

/-- **The natural cardinality is two.** The same \(G\) has \(\operatorname{Nat.card}(G)=2\).

Source: derived here. -/
theorem nat_card_group : Nat.card G = 2 := by
  rw [← Fintype.card_eq_nat_card, card_group]

/-- **The two original group elements are distinct.** The generator \(\tau\) differs from \(1\).

Source: derived here. -/
theorem generator_ne_one : τ ≠ (1 : G) := by decide

/-- **The full finite group is the original two-element pair.**
The native universal finite set is \(\{1,\tau\}\).

Source: derived here. -/
theorem univ_group : (Finset.univ : Finset G) = {1, τ} := by
  ext g
  rcases g with ⟨g⟩
  fin_cases g <;> simp [τ]

/-- **The group order is invertible over the rationals.** The scalar \(2\in\mathbf Q\) is a unit.

Source: derived here. -/
instance invertible_fintype_card : Invertible (Fintype.card G : ℚ) :=
  invertibleOfNonzero (by norm_num [card_group])

/-- **The natural group order is the same unit.**
Multiplication by \(\operatorname{Nat.card}(G)\) is invertible over \(\mathbf Q\).

Source: derived here. -/
instance invertible_nat_card : Invertible (Nat.card G : ℚ) :=
  invertibleOfNonzero (by norm_num [nat_card_group])

/-- **The native nontrivial regular representation.**
The object \(A=\mathbf Q[G]\) uses the existing left regular action, not a new action factory.

Source: derived here. -/
abbrev A : Rep ℚ G := Rep.leftRegular ℚ G

/-- **The original identity basis vector.** The vector \(e_1\in A\) has coefficient one at \(1\).

Source: derived here. -/
def e : A := MonoidAlgebra.single (1 : G) 1

/-- **The actual regular norm of the identity basis vector.**
The original norm satisfies \(N_A(e_1)=e_1+e_\tau\).

Source: derived here. -/
theorem norm_e : A.ρ.norm e = e + MonoidAlgebra.single τ 1 := by
  simp only [Representation.norm, univ_group, Finset.sum_pair generator_ne_one.symm]
  change (Representation.leftRegular ℚ G) 1 e +
    (Representation.leftRegular ℚ G) τ e = e + MonoidAlgebra.single τ 1
  simp [e, Representation.leftRegular, Representation.ofMulAction_single]

/-- **The actual average of an original regular basis vector.**
The native averaging map sends \(e_1\) to \(\tfrac12(e_1+e_\tau)\).

Source: derived here. -/
theorem average_e : A.ρ.averageMap e = (1 / 2 : ℚ) • (e + MonoidAlgebra.single τ 1) := by
  rw [averageMap_eq_invOf_smul_norm, LinearMap.smul_apply, norm_e]
  simp [card_group, invOf_eq_inv]

/-- **The averaged vector is nonzero.** Its coefficient at \(1\) is \(\tfrac12\).

Source: derived here. -/
theorem average_e_ne_zero : A.ρ.averageMap e ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : A => x.coeff (1 : G)) h
  norm_num [average_e, e, generator_ne_one] at h1

/-- **The averaging coefficient is nonidentity.**
The coefficient at \(\tau\) changes from zero in \(e_1\) to \(\tfrac12\) in \(P_Ae_1\).

Source: derived here. -/
theorem average_e_ne_e : A.ρ.averageMap e ≠ e := by
  intro h
  have hτ := congrArg (fun x : A => x.coeff τ) h
  norm_num [average_e, e, generator_ne_one] at hτ

/-- **The normalized native norm is an actual coefficient morphism.**
The representation endomorphism \(P=\tfrac12N_A\) uses the existing native norm.

Source: derived here. -/
def projector : A ⟶ A := (1 / 2 : ℚ) • (Rep.norm A).asHom

/-- **The coefficient projector has the native average as its underlying map.**
For every \(a\in A\), \(P(a)=P_A(a)\).

Source: derived here. -/
theorem projector_apply (a : A) : projector.hom a = A.ρ.averageMap a := by
  rw [averageMap_eq_invOf_smul_norm]
  change (1 / 2 : ℚ) • A.ρ.norm a = ⅟(Fintype.card G : ℚ) • A.ρ.norm a
  simp [card_group, invOf_eq_inv]

/-- **The actual coefficient projector is nonzero.** It sends \(e_1\) to a nonzero vector.

Source: derived here. -/
theorem projector_ne_zero : projector ≠ 0 := by
  intro h
  have he := congrArg (fun f : A ⟶ A => f.hom e) h
  exact average_e_ne_zero (by simpa only [projector_apply, map_zero] using he)

/-- **The actual coefficient projector is nonidentity.** It changes the original vector \(e_1\).

Source: derived here. -/
theorem projector_ne_identity : projector ≠ 𝟙 A := by
  intro h
  have he := congrArg (fun f : A ⟶ A => f.hom e) h
  exact average_e_ne_e (by simpa only [projector_apply, Rep.id_apply] using he)

/-- **The antisymmetric vector is nonzero.**
The original vector \(a_-=e_1-\rho_A(\tau)e_1=e_1-e_\tau\) has coefficient one at \(1\).

Source: derived here. -/
theorem antisymmetric_ne_zero : e - A.ρ τ e ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : A => x.coeff (1 : G)) h
  norm_num [A, Rep.leftRegular, Rep.ofMulAction, e, Representation.leftRegular,
    Representation.ofMulAction_single, generator_ne_one] at h1

/-- **The native coefficient projector kills the antisymmetric vector.**
The actual norm is constant on the action orbit, so \(P(a_-)=0\).

Source: derived here. -/
theorem projector_antisymmetric : projector.hom (e - A.ρ τ e) = 0 := by
  change (1 / 2 : ℚ) • A.ρ.norm (e - A.ρ τ e) = 0
  rw [map_sub, Representation.norm_self_apply, sub_self, smul_zero]

/-- **The coefficient projector is not an isomorphism of representations.**
It kills the displayed nonzero vector \(a_-\).

Source: derived here. -/
theorem projector_not_isIso : ¬ IsIso projector := by
  intro hp
  letI := hp
  have hi : Function.Injective projector.hom := (Rep.mono_iff_injective projector).1
    (inferInstance : Mono projector)
  exact antisymmetric_ne_zero (hi (by simpa only [map_zero] using projector_antisymmetric))

/-- **The coefficient projector is the identity on native invariants.**
For \(a\in A^G\), the actual coefficient map satisfies \(P(a)=a\).

Source: derived here. -/
theorem invariants_projector : (Rep.invariantsFunctor ℚ G).map projector = 𝟙 _ := by
  ext a
  apply Subtype.ext
  change projector.hom a = a
  rw [projector_apply]
  exact A.ρ.averageMap_id a a.2

/-- **The native degree-zero projector is the identity.**
The actual map \(H^0(G,P)\) acts as \(1\) on the original degree-zero cohomology object.

Source: derived here. -/
theorem projector_map_zero : map (MonoidHom.id G) projector 0 = 𝟙 _ := by
  apply (cancel_mono (H0Iso A).hom).1
  rw [map_id_comp_H0Iso_hom, invariants_projector, Category.comp_id, Category.id_comp]

/-- **The nonidentity coefficient projector induces an actual cochain quasi-isomorphism.**
The original map \(C^\bullet(G,P)\) is a quasi-isomorphism because \(P|_{A^G}=1\).

Source: derived here. -/
theorem projector_cochains_quasiIso :
    HomologicalComplex.QuasiIso (cochainsMap (MonoidHom.id G) projector) := by
  apply (quasiIso_cochainsMap_iff_invariants projector).2
  rw [invariants_projector]
  infer_instance

/-- **A nonzero original degree-zero class.**
The actual class \(p_A(e_1)\in H^0(G,A)\) is nonzero because its averaged vector is nonzero.

Source: derived here. -/
theorem averaged_class_ne_zero : averagingClassProjection A e ≠ 0 := by
  intro h
  exact average_e_ne_zero ((averagingClassProjection_apply_eq_zero_iff A e).1 h)

/-- **Both actual nonidentity coefficient routes preserve the displayed nonzero class.**
For \(P=\tfrac12N_A\), the routes \(H^0(P)(p_Ae_1)\) and \(p_A(Pe_1)\)
are both the original nonzero class \(p_Ae_1\).

Source: derived here. -/
theorem projector_class_routes :
    (map (MonoidHom.id G) projector 0 (averagingClassProjection A e),
      averagingClassProjection A (projector.hom e)) =
      (averagingClassProjection A e, averagingClassProjection A e) ∧
        averagingClassProjection A e ≠ 0 := by
  have hn := congrArg (fun f => f e) (averagingClassProjection_naturality projector)
  change map (MonoidHom.id G) projector 0 (averagingClassProjection A e) =
    averagingClassProjection A (projector.hom e) at hn
  rw [projector_map_zero] at hn
  change averagingClassProjection A e = averagingClassProjection A (projector.hom e) at hn
  refine ⟨?_, averaged_class_ne_zero⟩
  rw [projector_map_zero]
  change (averagingClassProjection A e, averagingClassProjection A (projector.hom e)) =
    (averagingClassProjection A e, averagingClassProjection A e)
  rw [← hn]

/-- **The nonzero complementary coefficient morphism.**
The map \(Q=1-P\) is the actual complement in the representation endomorphism group.

Source: derived here. -/
def complement : A ⟶ A := 𝟙 A - projector

/-- **The complement is the identity on the original antisymmetric vector.**
The actual coefficient map satisfies \(Q(a_-)=a_-\).

Source: derived here. -/
theorem complement_antisymmetric : complement.hom (e - A.ρ τ e) = e - A.ρ τ e := by
  change (e - A.ρ τ e) - projector.hom (e - A.ρ τ e) = e - A.ρ τ e
  rw [projector_antisymmetric, sub_zero]

/-- **The complementary coefficient morphism is nonzero.**
It fixes the displayed nonzero vector \(a_-\).

Source: derived here. -/
theorem complement_ne_zero : complement ≠ 0 := by
  intro h
  have ha := congrArg (fun f : A ⟶ A => f.hom (e - A.ρ τ e)) h
  exact antisymmetric_ne_zero (by simpa only [complement_antisymmetric, map_zero] using ha)

/-- **The whole original group-cohomology family kills the nonzero complement.**
For every \(n\ge0\), the actual coefficient map satisfies \(H^n(G,Q)=0\).

Source: derived here. -/
theorem all_complement_cohomology_zero (n : ℕ) :
    map (MonoidHom.id G) complement n = 0 := by
  have hf : ModuleCat.ofHom A.ρ.averageMap ≫ complement.toModuleCatHom = 0 := by
    ext a
    change A.ρ.averageMap a - projector.hom (A.ρ.averageMap a) = 0
    rw [projector_apply, A.ρ.averageMap_id _ (A.ρ.averageMap_invariant a), sub_self]
  exact (all_maps_eq_zero_iff_average_comp complement).2 hf n

/-- **Positive degrees of the same nontrivial representation vanish.**
The original object \(H^{n+1}(C_2,\mathbf Q[C_2])\) is zero for every \(n\ge0\).

Source: derived here. -/
theorem positive_cohomology_zero (n : ℕ) : IsZero (groupCohomology A (n + 1)) :=
  isZero_succ_of_invertible_card A n

end RationalRegularAveraging
