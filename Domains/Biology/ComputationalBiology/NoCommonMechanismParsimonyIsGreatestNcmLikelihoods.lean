/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

/-!
# The joint maximum under no common mechanism

This module defines unrooted phylogenetic trees, the joint likelihoods of `k` characters under
no common mechanism (one parameter vector per character), and the total parsimony length. For a
state set `S` of size `r = |S| ≥ 2`, equation (42) gives the largest joint likelihood as
`r ^ (-(totalLength T χ + k))`. Each character attains its single-character maximum by the
rooted case, since the model does not see the root, and the joint maximum is the product of the
per-character maxima.

Sources: C. Tuffley and M. Steel, "Links between maximum likelihood and maximum parsimony under a
simple model of site substitution", Bulletin of Mathematical Biology 59 (1997) 581–607,
doi:10.1007/BF02459467, Definitions 1–2, equations (38), (40), (42).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

/-- An **unrooted phylogenetic tree** on the taxa `X`: a finite tree whose leaves (degree-one
vertices) are exactly the labelled vertices, distinct taxa getting distinct leaves, and whose
other vertices have degree at least three. -/
structure UnrootedPhyloTree (X : Type) : Type 1 where
  /-- The vertex type. -/
  V : Type
  /-- The vertex type is finite. -/
  [fintype : Fintype V]
  /-- The tree. -/
  G : SimpleGraph V
  /-- Adjacency is decidable (so that degrees are defined). -/
  [decRel : DecidableRel G.Adj]
  /-- `G` is a tree. -/
  isTree : G.IsTree
  /-- The leaf of each taxon. -/
  label : X → V
  /-- Distinct taxa have distinct leaves. -/
  label_injective : Function.Injective label
  /-- The leaves are exactly the labelled vertices. -/
  degree_eq_one_iff : ∀ v, G.degree v = 1 ↔ v ∈ Set.range label
  /-- Every unlabelled vertex has degree at least three. -/
  three_le_degree : ∀ v ∉ Set.range label, 3 ≤ G.degree v

attribute [instance] UnrootedPhyloTree.fintype UnrootedPhyloTree.decRel

variable {X S : Type} [Fintype S]

open Classical in
/-- The set of joint likelihoods of `k` characters on `T` under no common mechanism: one
parameter vector per character, each in the box (equation (40)). -/
def ncmLikelihoods {k : ℕ} (T : UnrootedPhyloTree X) (χ : Fin k → X → S) : Set ℝ :=
  {L | ∃ p : Fin k → Sym2 T.V → ℝ, (∀ i, InBox (S := S) T.G (p i)) ∧
    L = ∏ i, charProb T.G T.label (p i) (χ i)}

open Classical in
/-- The total length (parsimony score) `l(X, T) = ∑ᵢ l(χᵢ, T)` (equation (38)). -/
noncomputable def totalLength {k : ℕ} (T : UnrootedPhyloTree X) (χ : Fin k → X → S) : ℕ :=
  ∑ i, charLength T.G T.label (χ i)

private theorem unrooted_taxa_nonempty {X : Type} (T : UnrootedPhyloTree X) : Nonempty X := by
  classical
  by_contra hX
  have hrange : ∀ v, v ∉ Set.range T.label := by
    rintro v ⟨x, _⟩
    exact hX ⟨x⟩
  have hdegree : ∀ v, 3 ≤ T.G.degree v := fun v => T.three_le_degree v (hrange v)
  have hsum : (∑ _v : T.V, 3) ≤ ∑ v : T.V, T.G.degree v :=
    Finset.sum_le_sum (fun v _ => hdegree v)
  have ht := T.isTree.card_edgeFinset
  have hd := T.G.sum_degrees_eq_twice_card_edges
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

private noncomputable def toRooted {X : Type} (T : UnrootedPhyloTree X) : RootedPhyloTree X :=
  { V := T.V
    G := T.G
    isTree := T.isTree
    label := T.label
    root := T.label (Classical.choice (unrooted_taxa_nonempty T))
    label_injective := T.label_injective
    degree_label := fun x => (T.degree_eq_one_iff _).mpr ⟨x, rfl⟩
    three_le_degree := fun v hv _ => T.three_le_degree v hv
    two_le_degree_root := fun h => (h ⟨_, rfl⟩).elim }

private theorem charProb_nonneg {X S V : Type} [Fintype S] [Fintype V]
    (hS : 2 ≤ Fintype.card S) (G : SimpleGraph V) (ℓ : X → V) (χ : X → S)
    (p : Sym2 V → ℝ) (hp : InBox (S := S) G p) : 0 ≤ charProb G ℓ p χ := by
  classical
  have h2 : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hS
  have h1 : (1 : ℝ) ≤ Fintype.card S := by linarith
  have hpos : (0 : ℝ) < Fintype.card S := by linarith
  unfold charProb
  apply Finset.sum_nonneg
  intro σ _
  unfold extProb
  apply mul_nonneg (inv_nonneg.mpr hpos.le)
  apply Finset.prod_nonneg
  intro e he
  have he' := hp e (SimpleGraph.mem_edgeFinset.mp he)
  split_ifs
  · exact div_nonneg he'.1 (sub_nonneg.mpr h1)
  · have hle : ((Fintype.card S : ℝ) - 1) / Fintype.card S ≤ 1 := by
      rw [div_le_iff₀ hpos]
      linarith
    exact sub_nonneg.mpr (he'.2.trans hle)

/-- **The joint maximum under no common mechanism** (Tuffley and Steel 1997, equation (42)): for
`k` characters taking values in a state set `S` of size `r = |S| ≥ 2`, the largest joint likelihood
on an unrooted tree `T` with one parameter vector per character is `r ^ (-(totalLength T χ + k))`.

Source: Tuffley and Steel (1997), equation (42). -/
public theorem isGreatest_ncmLikelihoods (hS : 2 ≤ Fintype.card S) {k : ℕ}
    (T : UnrootedPhyloTree X) (χ : Fin k → X → S) :
    IsGreatest (ncmLikelihoods T χ) (((Fintype.card S : ℝ) ^ (totalLength T χ + k))⁻¹) := by
  classical
  have hchar : ∀ i : Fin k, IsGreatest
      {P | ∃ p, InBox (S := S) T.G p ∧ P = charProb T.G T.label p (χ i)}
      (((Fintype.card S : ℝ) ^ (charLength T.G T.label (χ i) + 1))⁻¹) :=
    fun i => isGreatest_charProb_rooted hS (toRooted T) (χ i)
  have hmem : ∀ i : Fin k, ∃ p, InBox (S := S) T.G p ∧
      (((Fintype.card S : ℝ) ^ (charLength T.G T.label (χ i) + 1))⁻¹) =
        charProb T.G T.label p (χ i) :=
    fun i => (hchar i).1
  choose p hp hP using hmem
  have hsum : (∑ i, (charLength T.G T.label (χ i) + 1)) = totalLength T χ + k := by
    unfold totalLength
    rw [Finset.sum_add_distrib]
    congr 1
    simp
  have hprod : (∏ i, (((Fintype.card S : ℝ) ^ (charLength T.G T.label (χ i) + 1))⁻¹)) =
      (((Fintype.card S : ℝ) ^ (totalLength T χ + k))⁻¹) := by
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  refine ⟨?_, ?_⟩
  · rw [← hprod]
    exact ⟨p, hp, Finset.prod_congr rfl (fun i _ => hP i)⟩
  · rintro L ⟨q, hq, rfl⟩
    rw [← hprod]
    apply Finset.prod_le_prod₀
    · intro i _
      exact charProb_nonneg hS T.G T.label (χ i) (q i) (hq i)
    · intro i _
      have hmem : charProb T.G T.label (q i) (χ i) ∈
          {P | ∃ p, InBox (S := S) T.G p ∧ P = charProb T.G T.label p (χ i)} :=
        ⟨q i, hq i, rfl⟩
      exact mem_upperBounds.mp (hchar i).2 _ hmem

end WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
