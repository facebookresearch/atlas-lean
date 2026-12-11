/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourColor.Graph.Lift

/-!
# Transporting a rotation system of a contraction

A permutation `σ` of the darts of `G / xy` lifts to the permutation `liftPerm hxy σ` of the darts
of `G` that acts as `σ` on lifts and fixes the other darts. Lifting the reversal and a rotation
system `R'` of `G / xy` gives a hypermap isomorphic to the hypermap of `R'` together with fixed
darts (`liftIso`), so it is planar when `R'` is, with one component more for every fixed dart.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open SimpleGraph Equiv Equiv.Perm Function

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y : V} (hxy : G.Adj x y) [DecidableRel (contractEdge G x y).Adj]

/-- The darts of `G` that are not lifts of darts of `G / xy`. -/
abbrev NonLift : Type := ↥(Set.range (liftDart hxy))ᶜ

noncomputable instance : Fintype (NonLift hxy) := Fintype.ofFinite _

open Classical in
/-- The darts of `G` as lifts and non-lifts. -/
noncomputable def liftEquiv : (contractEdge G x y).Dart ⊕ NonLift hxy ≃ G.Dart :=
  (Equiv.sumCongr (Equiv.ofInjective _ (liftDart_injective hxy)) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl _)

omit [DecidableRel G.Adj] in
/-- The equivalence sends a dart $t$ of $G / xy$ to its lift $\hat t$. -/
theorem liftEquiv_inl (t : (contractEdge G x y).Dart) :
    liftEquiv hxy (Sum.inl t) = liftDart hxy t := rfl

omit [DecidableRel G.Adj] in
/-- The equivalence sends a non-lift to itself. -/
theorem liftEquiv_inr (c : NonLift hxy) : liftEquiv hxy (Sum.inr c) = c.1 := rfl

omit [DecidableRel G.Adj] in
/-- The inverse equivalence sends a lift $\hat t$ back to $t$. -/
theorem liftEquiv_symm_liftDart (t : (contractEdge G x y).Dart) :
    (liftEquiv hxy).symm (liftDart hxy t) = Sum.inl t := by
  rw [Equiv.symm_apply_eq]
  rfl

omit [DecidableRel G.Adj] in
/-- The inverse equivalence sends a non-lift to itself. -/
theorem liftEquiv_symm_of_notMem {δ : G.Dart} (hδ : δ ∉ Set.range (liftDart hxy)) :
    (liftEquiv hxy).symm δ = Sum.inr ⟨δ, hδ⟩ := by
  rw [Equiv.symm_apply_eq]
  rfl

/-- **Lifted permutation.** For a permutation $\sigma$ of the darts of $G / xy$, the permutation
of the darts of $G$ sending the lift of $t$ to the lift of $\sigma(t)$ and fixing the darts that
are not lifts. -/
noncomputable def liftPerm (σ : Perm (contractEdge G x y).Dart) : Perm G.Dart :=
  (liftEquiv hxy).permCongr (σ.sumCongr 1)

omit [DecidableRel G.Adj] in
/-- A lifted permutation acts on lifts as the original:
$\hat\sigma(\hat t) = \widehat{\sigma(t)}$. -/
theorem liftPerm_liftDart (σ : Perm (contractEdge G x y).Dart) (t : (contractEdge G x y).Dart) :
    liftPerm hxy σ (liftDart hxy t) = liftDart hxy (σ t) := by
  simp [liftPerm, liftEquiv_symm_liftDart, liftEquiv_inl]

omit [DecidableRel G.Adj] in
/-- A lifted permutation fixes every dart that is not a lift. -/
theorem liftPerm_of_notMem (σ : Perm (contractEdge G x y).Dart) {δ : G.Dart}
    (hδ : δ ∉ Set.range (liftDart hxy)) : liftPerm hxy σ δ = δ := by
  simp [liftPerm, liftEquiv_symm_of_notMem hxy hδ, liftEquiv_inr]

omit [DecidableRel G.Adj] in
/-- The inverse of a lifted permutation on lifts: $\hat\sigma^{-1}(\hat t) =
\widehat{\sigma^{-1}(t)}$. -/
theorem liftPerm_symm_liftDart (σ : Perm (contractEdge G x y).Dart)
    (t : (contractEdge G x y).Dart) :
    (liftPerm hxy σ).symm (liftDart hxy t) = liftDart hxy (σ.symm t) := by
  rw [Equiv.symm_apply_eq, liftPerm_liftDart, Equiv.apply_symm_apply]

omit [DecidableRel G.Adj] in
/-- The inverse of a lifted permutation, through the equivalence of darts with lifts and
non-lifts. -/
theorem liftPerm_symm_apply (σ : Perm (contractEdge G x y).Dart) (δ : G.Dart) :
    (liftPerm hxy σ).symm δ =
      liftEquiv hxy ((σ.sumCongr 1).symm ((liftEquiv hxy).symm δ)) := by
  rw [Equiv.symm_apply_eq, liftPerm, permCongr_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

omit [DecidableRel G.Adj] in
/-- Through the equivalence, a lifted permutation $\hat\sigma$ is $\sigma \oplus 1$. -/
theorem liftEquiv_symm_liftPerm (σ : Perm (contractEdge G x y).Dart) (δ : G.Dart) :
    (liftEquiv hxy).symm (liftPerm hxy σ δ) = (σ.sumCongr 1) ((liftEquiv hxy).symm δ) := by
  simp only [liftPerm, permCongr_apply, Equiv.symm_apply_apply]

omit [DecidableRel G.Adj] in
/-- Through the equivalence, the inverse of a lifted permutation is $(\sigma \oplus 1)^{-1}$. -/
theorem liftEquiv_symm_liftPerm_symm (σ : Perm (contractEdge G x y).Dart) (δ : G.Dart) :
    (liftEquiv hxy).symm ((liftPerm hxy σ).symm δ) =
      (σ.sumCongr 1).symm ((liftEquiv hxy).symm δ) := by
  rw [liftPerm_symm_apply, Equiv.symm_apply_apply]

/-- A lifted permutation has one more cycle for every dart that is not a lift. -/
theorem numOrbits_liftPerm (σ : Perm (contractEdge G x y).Dart) :
    numOrbits (liftPerm hxy σ) = numOrbits σ + Fintype.card (NonLift hxy) := by
  rw [numOrbits_eq_of_equiv (liftEquiv hxy).symm (liftPerm hxy σ) (σ.sumCongr 1)
    (liftEquiv_symm_liftPerm hxy σ), numOrbits_sumCongr, numOrbits_one, Nat.card_eq_fintype_card]

/-- The hypermap of the lifts of the reversal and of a rotation system is isomorphic to the
hypermap of the rotation system together with fixed darts. -/
noncomputable def liftIso (R' : RotationSystem (contractEdge G x y)) :
    (Hypermap.ofPerms (liftPerm hxy (dartSymm _)) (liftPerm hxy R'.rot)).Iso
      (R'.toHypermap.sum (Hypermap.trivialOn (NonLift hxy))) where
  toEquiv := (liftEquiv hxy).symm
  edge_comm δ := liftEquiv_symm_liftPerm hxy (dartSymm _) δ
  node_comm δ := liftEquiv_symm_liftPerm hxy R'.rot δ
  face_comm := fun (δ : G.Dart) => by
    refine (liftEquiv_symm_liftPerm_symm hxy R'.rot ((liftPerm hxy (dartSymm _)).symm δ)).trans ?_
    rw [liftEquiv_symm_liftPerm_symm hxy (dartSymm _) δ]
    cases (liftEquiv hxy).symm δ <;> rfl

/-- The hypermap with all functions trivial on $\beta$ has $\#\beta$ components. -/
theorem numComponents_trivialOn (β : Type) [Fintype β] [DecidableEq β] :
    (Hypermap.trivialOn β).numComponents = Fintype.card β := by
  have h := (Hypermap.planar_iff_eulerLhs_eq _).mp (Hypermap.planar_trivialOn β)
  have h1 : (Hypermap.trivialOn β).edgePerm = 1 := by ext; rfl
  have h2 : (Hypermap.trivialOn β).nodePerm = 1 := by ext; rfl
  have h3 : (Hypermap.trivialOn β).facePerm = 1 := by ext; rfl
  rw [Hypermap.eulerLhs, Hypermap.eulerRhs, h1, h2, h3, numOrbits_one] at h
  have hc : Nat.card (Hypermap.trivialOn β).Dart = Fintype.card β := Nat.card_eq_fintype_card
  have hc' : Fintype.card (Hypermap.trivialOn β).Dart = Fintype.card β := rfl
  rw [hc, hc'] at h
  omega

/-- **Euler sum of the lifted maps.** If the rotation system $R'$ of $G / xy$ is planar, then
$\#\hat e + \#\hat\rho + \#(\hat e \hat\rho) = 2 (c + \#N) + \#D$, where $\hat e$ and
$\hat\rho$ are the lifts of the reversal and of the rotation of $R'$, $c$ is the number of
components of the hypermap of $R'$, $\#N$ is the number of darts of $G$ that are not lifts,
$\#D$ is the number of darts of $G$, and $\#$ of a permutation is its number of cycles. -/
theorem eulerRhs_lift (R' : RotationSystem (contractEdge G x y)) (hp : R'.toHypermap.Planar) :
    numOrbits (liftPerm hxy (dartSymm _)) + numOrbits (liftPerm hxy R'.rot) +
        numOrbits (liftPerm hxy (dartSymm _) * liftPerm hxy R'.rot) =
      2 * (R'.toHypermap.numComponents + Fintype.card (NonLift hxy)) +
        Fintype.card G.Dart := by
  have hiso := liftIso hxy R'
  have hpl : (Hypermap.ofPerms (liftPerm hxy (dartSymm _)) (liftPerm hxy R'.rot)).Planar :=
    hiso.planar_iff.mpr ((Hypermap.planar_sum _ _).mpr ⟨hp, Hypermap.planar_trivialOn _⟩)
  have h := (Hypermap.planar_iff_eulerLhs_eq _).mp hpl
  rw [Hypermap.eulerLhs_ofPerms, Hypermap.eulerRhs_ofPerms, hiso.numComponents_eq,
    Hypermap.numComponents_sum, numComponents_trivialOn] at h
  omega

end MetaMathlibExt.FourColor
