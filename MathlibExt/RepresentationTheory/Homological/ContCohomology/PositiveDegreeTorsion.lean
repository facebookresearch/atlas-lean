/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.InflationDirectLimit
import Mathlib.Algebra.Homology.ShortComplex.Linear

/-!
# Positive-degree continuous cohomology of a profinite group is torsion

Let `k` be a commutative topological ring.

* `ContinuousCohomology.card_nsmul_eq_zero`: for a finite topological group `G` and
  `X : TopRep k G`, `Nat.card G` kills `Hⁿ⁺¹(G, X)`. No condition on the topology of `G` is needed:
  the sum of the values, `C(G, Y) → Y`, `f ↦ ∑ s, f s`, is `G`-equivariant and is a contracting
  homotopy for `Nat.card G` on the homogeneous cochains in positive degrees.
* `ContinuousCohomology.exists_nsmul_eq_zero_of_discreteTopology`: for a compact, zero-dimensional
  (for example profinite) group `G` and a discrete `G`-module `A`, every class of `Hⁿ⁺¹(G, A)` is
  killed by a positive integer. Every class is inflated from a finite quotient `G ⧸ U`
  (`ContinuousCohomology.bijective_directLimitInflation`), whose order kills it.

## References

* J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, Corollary 1.31, p. 70, and
  Corollary 4.3, p. 88.
-/

public section

open CategoryTheory

namespace ContinuousCohomology

universe u v w

section Homotopy

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

open TopRep

-- For finite `G`, the sum of the values `C(G, Y) → Y`, `f ↦ ∑ s, f s`, is `G`-equivariant.
private noncomputable def sumValues [Fintype G] (Y : TopRep.{max v w} k G) : Y.coind₁ ⟶ Y :=
  ConcreteCategory.ofHom (C := TopRep.{max v w} k G)
    { toContinuousLinearMap := ∑ s : G, ContinuousMap.evalCLM k s
      isIntertwining' := fun g => by
        refine ContinuousLinearMap.ext fun f => ?_
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, sum_apply,
          ContinuousMap.evalCLM_apply, ContRepresentation.coind₁_apply_apply, map_sum]
        exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun _ => rfl }

private theorem sumValues_apply [Fintype G] (Y : TopRep.{max v w} k G) (f : C(G, Y)) :
    (sumValues Y).hom f = ∑ s : G, f s := by
  change (∑ s : G, ContinuousMap.evalCLM k s : C(G, Y) →L[k] Y) f = ∑ s : G, f s
  simp only [sum_apply, ContinuousMap.evalCLM_apply]

-- On the resolution `X → C(G, X) → C(G, C(G, X)) → ⋯`, `d ≫ h + h ≫ d = Nat.card G`, where `h` is
-- the sum of the values: `(d f) s = f - d (f s)` sums to `Nat.card G • f - d (∑ s, f s)`.
private theorem d_comp_sumValues_add [Fintype G] (X : TopRep.{max v w} k G) (m : ℕ) :
    X.d (m + 1) ≫ sumValues (X.resolutionX (m + 1)) + sumValues (X.resolutionX m) ≫ X.d m =
      (Fintype.card G : k) • 𝟙 _ := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  refine ContinuousLinearMap.ext fun f => ?_
  change (sumValues (X.resolutionX (m + 1))).hom ((X.d (m + 1)).hom f) +
      (X.d m).hom ((sumValues (X.resolutionX m)).hom f) = (Fintype.card G : k) • f
  rw [sumValues_apply, sumValues_apply, hom_d_succ]
  simp only [ContIntertwiningMap.sub_apply, ContRepresentation.coind₁ι_toFun,
    ContRepresentation.coind₁Map_toFun, ContinuousMap.sub_apply, ContinuousMap.const_apply,
    ContinuousMap.comp_apply]
  rw [Finset.sum_sub_distrib, map_sum, Finset.sum_const, Finset.card_univ]
  exact (sub_add_cancel _ _).trans (Nat.cast_smul_eq_nsmul k _ _).symm

-- The same identity on the homogeneous cochains in degree `n + 1`.
private theorem smul_id_eq_d_comp_add [Fintype G] (X : TopRep.{max v w} k G) (n : ℕ) :
    (Fintype.card G : k) • 𝟙 (X.homogeneousCochains.X (n + 1)) =
      (X.homogeneousCochains.d (n + 1) (n + 1 + 1) ≫
          (invariantsFunctor k G).map (sumValues (X.resolutionX (n + 1 + 1))) :
            X.homogeneousCochains.X (n + 1) ⟶ X.homogeneousCochains.X (n + 1)) +
        ((invariantsFunctor k G).map (sumValues (X.resolutionX (n + 1))) ≫
          X.homogeneousCochains.d n (n + 1) :
            X.homogeneousCochains.X (n + 1) ⟶ X.homogeneousCochains.X (n + 1)) := by
  rw [homogeneousCochains.d_eq, homogeneousCochains.d_eq, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_add, d_comp_sumValues_add, Functor.map_smul, CategoryTheory.Functor.map_id]
  rfl

omit [TopologicalSpace k] in
-- On a short complex with `r • 𝟙 = g ≫ h₂ + h₁ ≫ f` in the middle, `r • 𝟙` is zero on homology.
private theorem smul_id_homology_eq_zero {C : Type*} [Category C] [Preadditive C] [Linear k C]
    (S : ShortComplex C) [S.HasHomology] (r : k) (h₁ : S.X₂ ⟶ S.X₁) (h₂ : S.X₃ ⟶ S.X₂)
    (key : r • 𝟙 S.X₂ = S.g ≫ h₂ + h₁ ≫ S.f) : r • 𝟙 S.homology = 0 := by
  have k₁ : h₁ ≫ S.f = r • 𝟙 _ - S.g ≫ h₂ := by rw [key]; abel
  have k₂ : S.g ≫ h₂ = r • 𝟙 _ - h₁ ≫ S.f := by rw [key]; abel
  let H : ShortComplex.Homotopy (r • 𝟙 S) 0 :=
    { h₀ := r • 𝟙 _ - S.f ≫ h₁
      h₀_f := by
        rw [Preadditive.sub_comp, Category.assoc, k₁, Preadditive.comp_sub, ← Category.assoc,
          S.zero, Limits.zero_comp, sub_zero, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
          Category.comp_id, sub_self]
      h₁ := h₁
      h₂ := h₂
      h₃ := r • 𝟙 _ - h₂ ≫ S.g
      g_h₃ := by
        rw [Preadditive.comp_sub, ← Category.assoc, k₂, Preadditive.sub_comp, Category.assoc,
          S.zero, Limits.comp_zero, sub_zero, Linear.smul_comp, Linear.comp_smul,
          Category.id_comp, Category.comp_id, sub_self]
      comm₁ := by
        rw [ShortComplex.smul_τ₁, ShortComplex.id_τ₁, ShortComplex.zero_τ₁, add_zero,
          add_sub_cancel]
      comm₂ := by
        rw [ShortComplex.smul_τ₂, ShortComplex.id_τ₂, ShortComplex.zero_τ₂, add_zero]
        exact key
      comm₃ := by
        rw [ShortComplex.smul_τ₃, ShortComplex.id_τ₃, ShortComplex.zero_τ₃, add_zero,
          sub_add_cancel] }
  have h := H.homologyMap_congr
  rw [ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id,
    ShortComplex.homologyMap_zero] at h
  exact h

end Homotopy

/-- **The order of a finite group kills its continuous cohomology in positive degrees.** Let `G` be
a finite topological group, with any topology, and `X` a topological representation of `G` over a
commutative topological ring `k`. Then `Nat.card G • x = 0` for every class `x` of
`Hⁿ⁺¹(G, X)`. The map `C(G, Y) → Y`, `f ↦ ∑ s, f s`, is `G`-equivariant, and on the homogeneous
cochains `d ∘ h + h ∘ d` is multiplication by `Nat.card G` in positive degrees.

For a discrete finite group this is J. S. Milne, *Class Field Theory*, version 4.03 (2020),
Chapter II, Corollary 1.31, p. 70: "If (G : 1) = m, then mH^r(G, M) = 0 for r > 0."; Milne
proves it through restriction and corestriction. The contracting homotopy `f ↦ ∑ s, f s`: No
source cited here states this step. -/
theorem card_nsmul_eq_zero {k G : Type*} [CommRing k] [TopologicalSpace k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Finite G] (X : TopRep k G) (n : ℕ)
    (x : continuousCohomology (n + 1) X) : Nat.card G • x = 0 := by
  have := Fintype.ofFinite G
  let S := X.homogeneousCochains.sc (n + 1)
  have key : (Fintype.card G : k) • 𝟙 S.X₂ =
      (S.g ≫ ((X.homogeneousCochains.XIsoOfEq (CochainComplex.next ℕ (n + 1))).hom ≫
          (TopRep.invariantsFunctor k G).map (sumValues (X.resolutionX (n + 1 + 1)))) :
            S.X₂ ⟶ S.X₂) +
        (((TopRep.invariantsFunctor k G).map (sumValues (X.resolutionX (n + 1))) ≫
          (X.homogeneousCochains.XIsoOfEq (CochainComplex.prev_nat_succ n).symm).hom) ≫ S.f :
            S.X₂ ⟶ S.X₂) := by
    change _ = (X.homogeneousCochains.d (n + 1) _ ≫ _ : S.X₂ ⟶ S.X₂) +
      (_ ≫ X.homogeneousCochains.d _ (n + 1) : S.X₂ ⟶ S.X₂)
    rw [Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d, ← Category.assoc,
      HomologicalComplex.d_comp_XIsoOfEq_hom]
    exact smul_id_eq_d_comp_add X n
  have h := congrArg (fun φ => (TopModuleCat.Hom.hom φ) x)
    (smul_id_homology_eq_zero S _ _ _ key)
  simp only [TopModuleCat.hom_smul, TopModuleCat.hom_zero, smul_apply, zero_apply] at h
  rw [Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul k]
  exact h

/-- **Positive-degree continuous cohomology of a profinite group with discrete coefficients is
torsion.** Let `G` be a compact, zero-dimensional (for example profinite) topological group and `A`
a discrete `G`-module over a commutative topological ring `k`, that is, a topological
representation with the discrete topology whose stabilizers are open. Then every class `x` of
`Hⁿ⁺¹(G, A)` is killed by a positive integer `m`. The class `x` is inflated from
`Hⁿ⁺¹(G ⧸ U, A^U)` for an open normal subgroup `U` (`bijective_directLimitInflation`), and
`G ⧸ U` is finite, so `m = Nat.card (G ⧸ U)` (`card_nsmul_eq_zero`).

J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, Corollary 4.3, p. 88: "For
every profinite group G and discrete G-module M, H^r(G, M) is a torsion group for all r > 0.
PROOF. Each of the groups H^r(G/H, M^H), r > 0, is torsion (see 1.31)." -/
theorem exists_nsmul_eq_zero_of_discreteTopology {k G : Type*} [CommRing k]
    [TopologicalSpace k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [ZeroDimensionalSpace G] (A : TopRep k G) [DiscreteTopology A]
    (hA : ∀ a : A, IsOpen {g | A.ρ g a = a}) (n : ℕ) (x : continuousCohomology (n + 1) A) :
    ∃ m : ℕ, 0 < m ∧ m • x = 0 := by
  classical
  obtain ⟨c, rfl⟩ := (bijective_directLimitInflation A hA (n + 1)).2 x
  have : Nonempty (OpenNormalSubgroup G)ᵒᵈ :=
    ⟨OrderDual.toDual ⟨⊤, ⟨fun _ _ _ ↦ trivial⟩⟩⟩
  obtain ⟨U, y, rfl⟩ := Module.DirectLimit.exists_of c
  rw [directLimitInflation_of]
  have : Finite (G ⧸ ((OrderDual.ofDual U).toOpenSubgroup : Subgroup G)) :=
    Subgroup.quotient_finite_of_isOpen _ (OrderDual.ofDual U).toOpenSubgroup.isOpen
  exact ⟨_, Nat.card_pos, by rw [← map_nsmul, card_nsmul_eq_zero, map_zero]⟩

end ContinuousCohomology

end
