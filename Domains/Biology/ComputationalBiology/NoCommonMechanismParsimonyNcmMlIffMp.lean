/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyRootStates
public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted
import all Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Maximum-likelihood trees are the maximum-parsimony trees

For a finite family of unrooted phylogenetic trees, the trees that maximize the likelihood under
no common mechanism are exactly those that minimize the total parsimony score.

## References

* C. Tuffley and M. Steel, "Links between maximum likelihood and maximum parsimony under a simple
  model of site substitution", Bulletin of Mathematical Biology 59 (1997), 581–607,
  doi:10.1007/BF02459467.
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
parameter vector per character, each in the box. -/
def ncmLikelihoods {k : ℕ} (T : UnrootedPhyloTree X) (χ : Fin k → X → S) : Set ℝ :=
  {L | ∃ p : Fin k → Sym2 T.V → ℝ, (∀ i, InBox (S := S) T.G (p i)) ∧
    L = ∏ i, charProb T.G T.label (p i) (χ i)}

open Classical in
/-- The total length (parsimony score) `l(X, T) = ∑ᵢ l(χᵢ, T)`. -/
noncomputable def totalLength {k : ℕ} (T : UnrootedPhyloTree X) (χ : Fin k → X → S) : ℕ :=
  ∑ i, charLength T.G T.label (χ i)

private noncomputable def rootTree (T : UnrootedPhyloTree X) : RootedPhyloTree X where
  V := T.V
  fintype := T.fintype
  G := T.G
  decRel := T.decRel
  isTree := T.isTree
  label := T.label
  root := Classical.choice T.isTree.connected.nonempty
  label_injective := T.label_injective
  degree_label x := (T.degree_eq_one_iff _).2 ⟨x, rfl⟩
  three_le_degree v hv _ := T.three_le_degree v hv
  two_le_degree_root hv := (by decide : 2 ≤ 3).trans (T.three_le_degree _ hv)

private theorem sup_ncmLikelihoods (hS : 2 ≤ Fintype.card S) {k : ℕ}
    (T : UnrootedPhyloTree X) (χ : Fin k → X → S) :
    sSup (ncmLikelihoods T χ) = ((Fintype.card S : ℝ) ^ (totalLength T χ + k))⁻¹ := by
  classical
  let best (i : Fin k) : ℝ := ((Fintype.card S : ℝ) ^ (charLength T.G T.label (χ i) + 1))⁻¹
  have hbest (i : Fin k) :
      IsGreatest {L | ∃ p, InBox (S := S) T.G p ∧ L = charProb T.G T.label p (χ i)} (best i) :=
    isGreatest_charProb_rooted hS (rootTree T) (χ i)
  have hmax : IsGreatest (ncmLikelihoods T χ) (∏ i, best i) := by
    constructor
    · choose p hp hprob using fun i => (hbest i).1
      exact ⟨p, hp, Finset.prod_congr rfl (fun i _ => hprob i)⟩
    · rintro L ⟨p, hp, rfl⟩
      apply Finset.prod_le_prod₀
      · intro i _
        exact Finset.sum_nonneg (fun σ _ => extProb_nonneg hS T.G (p i) (hp i) σ)
      · intro i _
        exact (hbest i).2 ⟨p i, hp i, rfl⟩
  rw [hmax.csSup_eq]
  simp only [best]
  rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
  simp [totalLength]

/-- **Maximum-likelihood trees are the maximum-parsimony trees** (Tuffley and Steel 1997): for any
finite family `F` of candidate unrooted phylogenetic trees and characters `χ₁, …, χ_k`, a tree of
the family maximizes the likelihood under no common mechanism exactly when it minimizes the
parsimony score: maximum likelihood and maximum parsimony choose the same tree or trees.

Source: Tuffley and Steel (1997). -/
public theorem ncm_ml_iff_mp (hS : 2 ≤ Fintype.card S) {m k : ℕ}
    (F : Fin m → UnrootedPhyloTree X) (χ : Fin k → X → S) (j : Fin m) :
    (∀ j', sSup (ncmLikelihoods (F j') χ) ≤ sSup (ncmLikelihoods (F j) χ)) ↔
      ∀ j', totalLength (F j) χ ≤ totalLength (F j') χ
    := by
  have hr : (1 : ℝ) < Fintype.card S := by
    exact_mod_cast (show 1 < Fintype.card S by omega)
  have hpow (n : ℕ) : 0 < (Fintype.card S : ℝ) ^ n := pow_pos (zero_lt_one.trans hr) n
  refine forall_congr' fun j' => ?_
  rw [sup_ncmLikelihoods hS, sup_ncmLikelihoods hS, inv_le_inv₀ (hpow _) (hpow _),
    pow_le_pow_iff_right₀ hr, add_le_add_iff_right]

end WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
