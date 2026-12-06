/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dollo(k) tumor phylogenies by reduction to perfect phylogeny

Cells are the rows and mutations the columns of a binary matrix `M : C → Mu → Option Bool`, in
which `none` is a missing entry. A *Dollo(k) phylogeny* (`DolloPhylogeny`) is a rooted tree whose
leaves are the cells, in which every mutation `m` is acquired at exactly one node (the gain
`m⁺`) and lost at no more than `k` nodes (the losses `m⁻₁, …, m⁻ₖ`). A cell carries `m` when
the path from the root to it passes the gain of `m` and none of its losses. Dollo(0) is the
directed perfect phylogeny model (`HasPerfectPhylogeny`) and Dollo(1) the persistent phylogeny
model.

The *extended matrix* (`extendedMatrix`) replaces column `m` by the `k + 1` columns
`m⁺, m⁻₁, …, m⁻ₖ`, indexed by `Mu × Option (Fin k)`: `(m, none)` is `m⁺` and `(m, some l)` is
`m⁻_(l+1)`. Where `M[c, m] = 1` it sets `M_e[c, m⁺] = 1` and `M_e[c, m⁻ₗ] = 0`; where `M[c, m]`
is `0` or missing it leaves all `k + 1` entries missing.

## Main results

* `hasPerfectPhylogeny_iff_forall_not_conflict`: a complete binary matrix has a directed perfect
  phylogeny iff no two columns are in conflict, that is, show all of `(0,1)`, `(1,0)`, `(1,1)`.
* `hasPerfectPhylogeny_iff_exists_isPerfectPhylogeny_withRoot`: the same matrix with an added
  all-zero root taxon has an unrooted perfect phylogeny in the sense of the four-gamete test
  `Cslib.Bioinformatics.Phylogenetics.Splits.exists_perfectPhylogeny_iff`.
* `exists_completion_hasDolloPhylogeny_iff`: **Proposition 1** of Ciccolella et al.: `M` has a
  completion with a Dollo(k) phylogeny iff `M_e` has a completion `M_e*` with a perfect phylogeny
  such that `M_e*[c, m⁺] - ∑ₗ M_e*[c, m⁻ₗ] = M[c, m]` on known entries and `≥ 0` on missing ones.
* `exists_conflictIndicators_iff_forall_not_conflict`: the conflict-indicator constraints
  (Eqs. (7)–(10)) of the maximum-likelihood ILP are satisfiable iff no two columns conflict.
* `logLikelihood_eq_linear`: when every inferred genotype `F(c, m)` is binary, the objective
  (Eq. (3)) is a linear function of the `F(c, m)`.

## Conventions

* A rooted tree is given by its ancestor relation (`RootedTree`). Each cell sits at a leaf, and
  cells drawn from one subpopulation may share a leaf; a node may carry several gains and losses
  (an edge with several changes).
* Each loss of `m` lies strictly below the gain of `m` and below no other loss of `m`, so every
  loss removes `m` from a lineage that carries it.
* The objective sums only over known entries, as the source states that unknown entries do not
  enter it; `Real.log` is Lean's total logarithm (`Real.log 0 = 0`).

## References

* S. Ciccolella, M. Soto Gomez, M. D. Patterson, G. Della Vedova, I. Hajirasouliha and
  P. Bonizzoni, *gpps: an ILP-based approach for inferring cancer progression with mutation
  losses from single cell data*, BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods,
  <https://doi.org/10.1186/s12859-020-03736-7>.
* P. Bonizzoni, S. Ciccolella, G. Della Vedova and M. Soto, *Beyond perfect phylogeny:
  multisample phylogeny reconstruction via ILP*, ACM-BCB 2017 (the source's reference for
  Proposition 1).
* D. Gusfield, *Efficient algorithms for inferring evolutionary trees*, Networks 21 (1991),
  19–28.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.DolloReduction

open Cslib.Bioinformatics.Phylogenetics

/-! ### Rooted trees and Dollo(k) phylogenies -/

/-- **Rooted tree given by its ancestor relation.** `anc u v` says that `u` lies on the path from
the root to `v`, with `anc v v`. The fields make `anc` a partial order (`anc_refl`, `anc_trans`,
`anc_antisymm`) with least element `root` (`root_anc`) in which any two ancestors of a node are
comparable (`anc_total`). A proper ancestor of `v` is an ancestor other than `v`; `u` is the
parent of `v`, and an edge joins them, when `u` is a proper ancestor of `v` and every proper
ancestor of `v` is an ancestor of `u`. -/
structure RootedTree (V : Type) where
  /-- `anc u v`: the node `u` lies on the path from the root to `v` (`u = v` allowed). -/
  anc : V → V → Prop
  /-- The root, ancestor of every node. -/
  root : V
  anc_refl : ∀ v, anc v v
  anc_trans : ∀ u v w, anc u v → anc v w → anc u w
  anc_antisymm : ∀ u v, anc u v → anc v u → u = v
  root_anc : ∀ v, anc root v
  anc_total : ∀ u v w, anc u w → anc v w → anc u v ∨ anc v u

/-- **Dollo(k) phylogeny of cells and mutations.** A rooted tree on the nodes `V` with:

* each cell `c` at a leaf `leaf c`, a node with no node below it (cells drawn from one
  subpopulation may share a leaf);
* each mutation `m` acquired at exactly one node `gain m`, the node labeled `m⁺`, which is not
  the root (the root is the unmutated ancestor);
* for each loss slot `l : Fin k`, either no loss (`loss m l = none`) or a node `v` labeled
  `m⁻_(l+1)` (`loss m l = some v`), so `m` is lost at no more than `k` nodes;
* every loss of `m` strictly below the gain of `m`, and two different loss slots of `m` at nodes
  of which neither is an ancestor of the other (in particular at distinct nodes): each loss
  removes `m` from a lineage that carries it, and no root-to-leaf path loses `m` twice.

With `k = 0` there are no losses and the tree is a directed perfect phylogeny.

Source: S. Ciccolella et al., *gpps: an ILP-based approach for inferring cancer progression with
mutation losses from single cell data*, BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods
(a phylogeny is a rooted tree labeled by mutation gains and losses, with the rows mapped to its
leaves), “The model of evolution” (the Dollo(k) model and the loss nodes `m⁻ᵢ`), and “Hill
climbing” (loss nodes that no longer apply are contracted),
https://doi.org/10.1186/s12859-020-03736-7. -/
structure DolloPhylogeny (k : ℕ) (C Mu V : Type) extends RootedTree V where
  /-- The leaf of each cell. -/
  leaf : C → V
  /-- The node labeled `m⁺`, where mutation `m` is acquired. -/
  gain : Mu → V
  /-- The node labeled `m⁻_(l+1)`, if the `l`-th loss of `m` occurs. -/
  loss : Mu → Fin k → Option V
  eq_of_anc_leaf : ∀ c v, anc (leaf c) v → v = leaf c
  gain_ne_root : ∀ m, gain m ≠ root
  gain_anc_loss : ∀ m l v, loss m l = some v → anc (gain m) v ∧ gain m ≠ v
  not_anc_loss : ∀ m l l' v v', l ≠ l' → loss m l = some v → loss m l' = some v' → ¬ anc v v'

variable {k : ℕ} {C Mu P V : Type}

/-- **Mutation state of a cell in a Dollo(k) phylogeny.** Cell `c` carries mutation `m` when the
path from the root to its leaf passes the gain node of `m` and none of the loss nodes of `m`.

Source: S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods and “The
model of evolution”: the state of a leaf is the set of mutations acquired on the path from the
root to it and not lost there, https://doi.org/10.1186/s12859-020-03736-7. -/
def DolloPhylogeny.Carries (T : DolloPhylogeny k C Mu V) (c : C) (m : Mu) : Prop :=
  T.anc (T.gain m) (T.leaf c) ∧ ∀ l v, T.loss m l = some v → ¬ T.anc v (T.leaf c)

/-- **A Dollo(k) phylogeny explains a complete binary matrix** `A : C → Mu → Bool` when
`A c m = true` exactly for the cells `c` that carry the mutation `m`: the row of each cell is the
state of its leaf.

Source: S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods (a tree
encodes a matrix when the set of columns that are `1` in each row is the state of the row's
leaf), https://doi.org/10.1186/s12859-020-03736-7. -/
def DolloPhylogeny.Explains (T : DolloPhylogeny k C Mu V) (A : C → Mu → Bool) : Prop :=
  ∀ c m, A c m = true ↔ T.Carries c m

/-- **Complete binary matrix with a Dollo(k) phylogeny.** Some Dollo(k) phylogeny on a finite
node type explains `A`. Dollo(1) is the persistent phylogeny model.

Source: S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, “The model
of evolution”, https://doi.org/10.1186/s12859-020-03736-7. -/
def HasDolloPhylogeny (k : ℕ) (A : C → Mu → Bool) : Prop :=
  ∃ (V : Type) (_ : Finite V) (T : DolloPhylogeny k C Mu V), T.Explains A

/-- **Complete binary matrix with a directed perfect phylogeny.** A Dollo(0) phylogeny explains
`A`: a rooted tree with unmutated root and the cells as leaves in which every character is
acquired at exactly one node and never lost.

Source: S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, “The model
of evolution” (Dollo(0) is the perfect phylogeny model), https://doi.org/10.1186/s12859-020-03736-7.
-/
def HasPerfectPhylogeny (A : C → P → Bool) : Prop :=
  HasDolloPhylogeny 0 A

/-- **Completion of an incomplete binary matrix.** `A` fills every entry of `M` and agrees with
`M` on its known entries: `M c p = some b` implies `A c p = b`. -/
def IsCompletion (M : C → P → Option Bool) (A : C → P → Bool) : Prop :=
  ∀ c p b, M c p = some b → A c p = b

/-- **Conflicting columns.** Columns `p` and `q` of a complete binary matrix are in conflict when
they show all three configurations `(0,1)`, `(1,0)` and `(1,1)` in some rows.

Source: S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, “The model
of evolution”, https://doi.org/10.1186/s12859-020-03736-7. -/
def Conflict (A : C → P → Bool) (p q : P) : Prop :=
  (∃ c, A c p = false ∧ A c q = true) ∧ (∃ c, A c p = true ∧ A c q = false) ∧
    ∃ c, A c p = true ∧ A c q = true

instance [Fintype C] (A : C → P → Bool) : DecidableRel (Conflict A) :=
  fun p q => inferInstanceAs (Decidable ((∃ c, A c p = false ∧ A c q = true) ∧
    (∃ c, A c p = true ∧ A c q = false) ∧ ∃ c, A c p = true ∧ A c q = true))

/-! ### The directed perfect phylogeny theorem -/

/-- Columns given by nodes of a tree, or empty, never conflict. -/
private theorem not_conflict_of_clusters (T : RootedTree V) (leaf : C → V) (A : C → P → Bool)
    (h : ∀ p, (∃ v, ∀ c, A c p = true ↔ T.anc v (leaf c)) ∨ ∀ c, A c p = false) (p q : P) :
    ¬ Conflict A p q := by
  rintro ⟨⟨c₁, h₁p, h₁q⟩, ⟨c₂, h₂p, h₂q⟩, ⟨c₃, h₃p, h₃q⟩⟩
  rcases h p with ⟨u, hu⟩ | hp
  · rcases h q with ⟨v, hv⟩ | hq
    · rcases T.anc_total u v (leaf c₃) ((hu c₃).1 h₃p) ((hv c₃).1 h₃q) with huv | hvu
      · have := (hu c₁).2 (T.anc_trans _ _ _ huv ((hv c₁).1 h₁q))
        rw [h₁p] at this
        exact Bool.false_ne_true this
      · have := (hv c₂).2 (T.anc_trans _ _ _ hvu ((hu c₂).1 h₂p))
        rw [h₂q] at this
        exact Bool.false_ne_true this
    · rw [hq c₃] at h₃q
      exact Bool.false_ne_true h₃q
  · rw [hp c₃] at h₃p
    exact Bool.false_ne_true h₃p

/-- Column `q` lies strictly below column `p` in the inclusion order of their supports, with
ties broken by the rank `r`. -/
private def colLt (A : C → P → Bool) (r : P → ℕ) (p q : P) : Prop :=
  (∃ c, A c q = true) ∧ (∀ c, A c q = true → A c p = true) ∧
    ((∀ c, A c p = true → A c q = true) → r p < r q)

private theorem colLt_trans {A : C → P → Bool} {r : P → ℕ} {p q s : P}
    (h₁ : colLt A r p q) (h₂ : colLt A r q s) : colLt A r p s :=
  ⟨h₂.1, fun c hc => h₁.2.1 c (h₂.2.1 c hc), fun h =>
    (h₁.2.2 fun c hc => h₂.2.1 c (h c hc)).trans (h₂.2.2 fun c hc => h c (h₁.2.1 c hc))⟩

private theorem colLt_asymm {A : C → P → Bool} {r : P → ℕ} {p q : P}
    (h₁ : colLt A r p q) (h₂ : colLt A r q p) : False :=
  lt_asymm (h₁.2.2 h₂.2.1) (h₂.2.2 h₁.2.1)

private theorem colLt_trichotomy {A : C → P → Bool} {r : P → ℕ} (hr : Function.Injective r)
    (hlam : ∀ p q c, A c p = true → A c q = true →
      (∀ d, A d q = true → A d p = true) ∨ ∀ d, A d p = true → A d q = true)
    {p q : P} {c : C} (hp : A c p = true) (hq : A c q = true) :
    p = q ∨ colLt A r p q ∨ colLt A r q p := by
  by_cases h₁ : ∀ d, A d q = true → A d p = true <;>
    by_cases h₂ : ∀ d, A d p = true → A d q = true
  · rcases lt_trichotomy (r p) (r q) with h | h | h
    · exact Or.inr (Or.inl ⟨⟨c, hq⟩, h₁, fun _ => h⟩)
    · exact Or.inl (hr h)
    · exact Or.inr (Or.inr ⟨⟨c, hp⟩, h₂, fun _ => h⟩)
  · exact Or.inr (Or.inl ⟨⟨c, hq⟩, h₁, fun h => absurd h h₂⟩)
  · exact Or.inr (Or.inr ⟨⟨c, hp⟩, h₂, fun h => absurd h h₁⟩)
  · exact ((hlam p q c hp hq).elim h₁ h₂).elim

/-- The ancestor relation of the tree built from the columns of `A`: the root `none`, a node
`some (.inl p)` per column and a leaf `some (.inr c)` per row. -/
private def treeAnc (A : C → P → Bool) (r : P → ℕ) : Option (P ⊕ C) → Option (P ⊕ C) → Prop
  | none, _ => True
  | some _, none => False
  | some (.inl p), some (.inl q) => p = q ∨ colLt A r p q
  | some (.inl p), some (.inr c) => A c p = true
  | some (.inr _), some (.inl _) => False
  | some (.inr c), some (.inr d) => c = d

private theorem treeAnc_refl (A : C → P → Bool) (r : P → ℕ) : ∀ v, treeAnc A r v v
  | none => trivial
  | some (.inl _) => Or.inl rfl
  | some (.inr _) => rfl

private theorem treeAnc_trans (A : C → P → Bool) (r : P → ℕ) :
    ∀ u v w, treeAnc A r u v → treeAnc A r v w → treeAnc A r u w
  | none, _, _, _, _ => trivial
  | some _, none, _, h, _ => False.elim h
  | some (.inl _), some (.inl _), none, _, h => False.elim h
  | some (.inl _), some (.inl _), some (.inl _), h₁, h₂ => by
      rcases h₁ with rfl | h₁
      · exact h₂
      rcases h₂ with rfl | h₂
      · exact Or.inr h₁
      exact Or.inr (colLt_trans h₁ h₂)
  | some (.inl _), some (.inl _), some (.inr e), h₁, h₂ => by
      rcases h₁ with rfl | h₁
      · exact h₂
      exact h₁.2.1 e h₂
  | some (.inl _), some (.inr _), none, _, h => False.elim h
  | some (.inl _), some (.inr _), some (.inl _), _, h => False.elim h
  | some (.inl _), some (.inr d), some (.inr e), h₁, h₂ => by
      obtain rfl : d = e := h₂
      exact h₁
  | some (.inr _), some (.inl _), _, h, _ => False.elim h
  | some (.inr _), some (.inr _), none, _, h => False.elim h
  | some (.inr _), some (.inr _), some (.inl _), _, h => False.elim h
  | some (.inr c), some (.inr d), some (.inr e), h₁, h₂ => by
      obtain rfl : c = d := h₁
      exact h₂

private theorem treeAnc_antisymm (A : C → P → Bool) (r : P → ℕ) :
    ∀ u v, treeAnc A r u v → treeAnc A r v u → u = v
  | none, none, _, _ => rfl
  | none, some _, _, h => False.elim h
  | some _, none, h, _ => False.elim h
  | some (.inl _), some (.inl _), h₁, h₂ => by
      rcases h₁ with rfl | h₁
      · rfl
      rcases h₂ with rfl | h₂
      · rfl
      exact (colLt_asymm h₁ h₂).elim
  | some (.inl _), some (.inr _), _, h => False.elim h
  | some (.inr _), some (.inl _), h, _ => False.elim h
  | some (.inr c), some (.inr d), h, _ => by
      obtain rfl : c = d := h
      rfl

private theorem treeAnc_total {A : C → P → Bool} {r : P → ℕ} (hr : Function.Injective r)
    (hlam : ∀ p q c, A c p = true → A c q = true →
      (∀ d, A d q = true → A d p = true) ∨ ∀ d, A d p = true → A d q = true) :
    ∀ u v w, treeAnc A r u w → treeAnc A r v w → treeAnc A r u v ∨ treeAnc A r v u
  | none, _, _, _, _ => Or.inl trivial
  | some _, none, _, _, _ => Or.inr trivial
  | some _, some _, none, h, _ => False.elim h
  | some (.inl _), some (.inl _), some (.inl _), h₁, h₂ => by
      rcases h₁ with rfl | h₁
      · exact Or.inr h₂
      rcases h₂ with rfl | h₂
      · exact Or.inl (Or.inr h₁)
      obtain ⟨c, hc⟩ := h₁.1
      rcases colLt_trichotomy hr hlam (h₁.2.1 c hc) (h₂.2.1 c hc) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  | some (.inl _), some (.inl _), some (.inr _), h₁, h₂ => by
      rcases colLt_trichotomy hr hlam h₁ h₂ with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  | some (.inl _), some (.inr _), some (.inl _), _, h => False.elim h
  | some (.inl _), some (.inr d), some (.inr e), h₁, h₂ => by
      obtain rfl : d = e := h₂
      exact Or.inl h₁
  | some (.inr _), some (.inl _), some (.inl _), h, _ => False.elim h
  | some (.inr c), some (.inl _), some (.inr e), h₁, h₂ => by
      obtain rfl : c = e := h₁
      exact Or.inr h₂
  | some (.inr _), some (.inr _), some (.inl _), h, _ => False.elim h
  | some (.inr c), some (.inr d), some (.inr e), h₁, h₂ => by
      obtain rfl : c = e := h₁
      obtain rfl : d = c := h₂
      exact Or.inl rfl

private theorem treeAnc_leaf (A : C → P → Bool) (r : P → ℕ) (c : C) :
    ∀ v, treeAnc A r (some (.inr c)) v → v = some (.inr c)
  | none, h => False.elim h
  | some (.inl _), h => False.elim h
  | some (.inr d), h => by
      obtain rfl : c = d := h
      rfl

/-- The rooted tree of a laminar family of columns. -/
private def laminarTree (A : C → P → Bool) (r : P → ℕ) (hr : Function.Injective r)
    (hlam : ∀ p q c, A c p = true → A c q = true →
      (∀ d, A d q = true → A d p = true) ∨ ∀ d, A d p = true → A d q = true) :
    RootedTree (Option (P ⊕ C)) where
  anc := treeAnc A r
  root := none
  anc_refl := treeAnc_refl A r
  anc_trans := treeAnc_trans A r
  anc_antisymm := treeAnc_antisymm A r
  root_anc _ := trivial
  anc_total := treeAnc_total hr hlam

/-- Columns without conflicts that share a row are nested. -/
private theorem nested_of_not_conflict {A : C → P → Bool} (h : ∀ p q, ¬ Conflict A p q)
    (p q : P) (c : C) (hp : A c p = true) (hq : A c q = true) :
    (∀ d, A d q = true → A d p = true) ∨ ∀ d, A d p = true → A d q = true := by
  by_cases h₁ : ∀ d, A d q = true → A d p = true
  · exact Or.inl h₁
  refine Or.inr fun d hd => ?_
  by_contra hdq
  obtain ⟨e, he⟩ := not_forall.mp h₁
  obtain ⟨heq, hep⟩ := Classical.not_imp.mp he
  exact h p q ⟨⟨e, by simpa using hep, heq⟩, ⟨d, hd, by simpa using hdq⟩, ⟨c, hp, hq⟩⟩

/-- **Directed perfect phylogeny theorem.** A complete binary matrix `A` with finitely many rows
and columns has a directed perfect phylogeny (a Dollo(0) phylogeny: unmutated root, each
character acquired once and never lost) iff no two of its columns are in conflict, i.e. show all
of `(0,1)`, `(1,0)` and `(1,1)`.

Source: S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, “The model
of evolution” (the characterization recalled from D. Gusfield, Networks 21 (1991), 19–28),
https://doi.org/10.1186/s12859-020-03736-7. -/
theorem hasPerfectPhylogeny_iff_forall_not_conflict [Finite C] [Finite P] (A : C → P → Bool) :
    HasPerfectPhylogeny A ↔ ∀ p q, ¬ Conflict A p q := by
  constructor
  · rintro ⟨V, _, T, hT⟩
    refine not_conflict_of_clusters T.toRootedTree T.leaf A fun p =>
      Or.inl ⟨T.gain p, fun c => ?_⟩
    rw [hT c p]
    exact ⟨fun h => h.1, fun h => ⟨h, fun l => l.elim0⟩⟩
  · intro h
    obtain ⟨r, hr⟩ := Countable.exists_injective_nat P
    refine ⟨Option (P ⊕ C), inferInstance,
      { toRootedTree := laminarTree A r hr (nested_of_not_conflict h)
        leaf := fun c => some (.inr c)
        gain := fun p => some (.inl p)
        loss := fun _ l => l.elim0
        eq_of_anc_leaf := treeAnc_leaf A r
        gain_ne_root := fun _ => Option.some_ne_none _
        gain_anc_loss := fun _ l => l.elim0
        not_anc_loss := fun _ l => l.elim0 }, fun c p => ?_⟩
    exact ⟨fun h => ⟨h, fun l => l.elim0⟩, fun h => h.1⟩

/-- **Matrix with an all-zero root taxon.** `withRoot A` adds to the rows of `A` a row `none`
that is `0` in every column, the unmutated root of a directed phylogeny. -/
def withRoot (A : C → P → Bool) : Option C → P → Bool
  | none, _ => false
  | some c, p => A c p

/-- **Four gametes after adding the root taxon are a conflict.** Once an all-zero row is added,
two columns show all four gametes `(0,0), (0,1), (1,0), (1,1)` iff the original columns are in
conflict. -/
theorem fourGametes_withRoot_iff_conflict (A : C → P → Bool) (p q : P) :
    Splits.FourGametes (withRoot A · p) (withRoot A · q) ↔ Conflict A p q := by
  constructor
  · intro h
    obtain ⟨_ | c₁, h₁p, h₁q⟩ := h false true
    · exact absurd h₁q Bool.false_ne_true
    obtain ⟨_ | c₂, h₂p, h₂q⟩ := h true false
    · exact absurd h₂p Bool.false_ne_true
    obtain ⟨_ | c₃, h₃p, h₃q⟩ := h true true
    · exact absurd h₃p Bool.false_ne_true
    exact ⟨⟨c₁, h₁p, h₁q⟩, ⟨c₂, h₂p, h₂q⟩, ⟨c₃, h₃p, h₃q⟩⟩
  · rintro ⟨⟨c₁, h₁p, h₁q⟩, ⟨c₂, h₂p, h₂q⟩, ⟨c₃, h₃p, h₃q⟩⟩ b b'
    cases b <;> cases b'
    · exact ⟨none, rfl, rfl⟩
    · exact ⟨some c₁, h₁p, h₁q⟩
    · exact ⟨some c₂, h₂p, h₂q⟩
    · exact ⟨some c₃, h₃p, h₃q⟩

/-- **Directed and unrooted perfect phylogenies.** A complete binary matrix on a nonempty finite
set of cells and finitely many columns has a directed perfect phylogeny iff the matrix with an
added all-zero root taxon has an unrooted binary perfect phylogeny: by the four-gamete test,
both say that no two columns are in conflict.

Source: G. F. Estabrook, C. S. Johnson Jr. and F. R. McMorris, *A mathematical foundation for the
analysis of cladistic character compatibility*, Math. Biosci. 29 (1976), 181–187 (the
four-gamete test); D. Gusfield, *Efficient algorithms for inferring evolutionary trees*,
Networks 21 (1991), 19–28 (directed perfect phylogenies with an all-zero root). -/
theorem hasPerfectPhylogeny_iff_exists_isPerfectPhylogeny_withRoot [Fintype C] [DecidableEq C]
    [Nonempty C] [Finite P] (A : C → P → Bool) :
    HasPerfectPhylogeny A ↔ ∃ T, Splits.IsPerfectPhylogeny T (withRoot A) := by
  have hX : 1 < Fintype.card (Option C) := by simpa using Fintype.card_pos (α := C)
  rw [hasPerfectPhylogeny_iff_forall_not_conflict, Splits.exists_perfectPhylogeny_iff hX]
  simp only [fourGametes_withRoot_iff_conflict]

/-! ### The extended matrix and Proposition 1 -/

/-- **Extended matrix of an incomplete binary matrix.** Column `m` of `M` becomes the `k + 1`
columns `(m, none) = m⁺` and `(m, some l) = m⁻_(l+1)` for `l : Fin k`. Where `M[c, m] = 1`,
`M_e[c, m⁺] = 1` and `M_e[c, m⁻_(l+1)] = 0`; where `M[c, m]` is `0` or missing, all `k + 1`
entries are missing.

Source: S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods,
Proposition 1, conditions (1)–(2), https://doi.org/10.1186/s12859-020-03736-7. -/
def extendedMatrix (k : ℕ) (M : C → Mu → Option Bool) (c : C) (p : Mu × Option (Fin k)) :
    Option Bool :=
  if M c p.1 = some true then some p.2.isNone else none

/-- **Inferred genotype.** For a complete extended matrix `E`,
`F(c, m) = E[c, m⁺] - ∑_(l < k) E[c, m⁻_(l+1)]`, an integer with entries read as `0` and `1`.

Source: S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods,
Proposition 1 and “The ILP formulation”, Eq. (4), https://doi.org/10.1186/s12859-020-03736-7. -/
def inferredGenotype (E : C → Mu × Option (Fin k) → Bool) (c : C) (m : Mu) : ℤ :=
  ((E c (m, none)).toNat : ℤ) - ∑ l : Fin k, ((E c (m, some l)).toNat : ℤ)

/-- **The inferred genotype is binary exactly when it is nonnegative.** `F(c, m) ≤ 1` always,
so `F(c, m) ∈ {0, 1}` iff `E[c, m⁺] ≥ ∑ₗ E[c, m⁻ₗ]`. -/
theorem inferredGenotype_eq_zero_or_one_iff (E : C → Mu × Option (Fin k) → Bool) (c : C)
    (m : Mu) : inferredGenotype E c m = 0 ∨ inferredGenotype E c m = 1 ↔
      0 ≤ inferredGenotype E c m := by
  have h1 : ((E c (m, none)).toNat : ℤ) ≤ 1 := by exact_mod_cast Bool.toNat_le _
  have h2 : 0 ≤ ∑ l : Fin k, ((E c (m, some l)).toNat : ℤ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  unfold inferredGenotype
  omega

/-- **Dollo(k) completions by reduction to perfect phylogeny on the extended matrix.** For an
incomplete binary matrix `M` with finitely many cells and mutations and any `k`, `M` has a
completion `M*` with a Dollo(k) phylogeny iff the extended matrix `M_e` has a completion `M_e*`
with a directed perfect phylogeny such that, with `F(c, m) = M_e*[c, m⁺] - ∑ₗ M_e*[c, m⁻ₗ]`,
`F(c, m) = M[c, m]` whenever `M[c, m] ∈ {0, 1}` and `F(c, m) ≥ 0` whenever `M[c, m]` is
missing.

Source: S. Ciccolella et al., *gpps: an ILP-based approach for inferring cancer progression with
mutation losses from single cell data*, BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods,
Proposition 1, https://doi.org/10.1186/s12859-020-03736-7. -/
theorem exists_completion_hasDolloPhylogeny_iff [Finite C] [Finite Mu] (k : ℕ)
    (M : C → Mu → Option Bool) :
    (∃ A, IsCompletion M A ∧ HasDolloPhylogeny k A) ↔
      ∃ E, IsCompletion (extendedMatrix k M) E ∧ HasPerfectPhylogeny E ∧
        ∀ c m, (∀ b, M c m = some b → inferredGenotype E c m = b.toNat) ∧
          (M c m = none → 0 ≤ inferredGenotype E c m) := by
  classical
  constructor
  · rintro ⟨A, hA, V, _, T, hT⟩
    let E : C → Mu × Option (Fin k) → Bool := fun c p =>
      p.2.elim (decide (T.anc (T.gain p.1) (T.leaf c)))
        fun l => decide (∃ v, T.loss p.1 l = some v ∧ T.anc v (T.leaf c))
    have hE0 : ∀ c m, E c (m, none) = decide (T.anc (T.gain m) (T.leaf c)) := fun _ _ => rfl
    have hE1 : ∀ c m l, E c (m, some l) =
        decide (∃ v, T.loss m l = some v ∧ T.anc v (T.leaf c)) := fun _ _ _ => rfl
    have hF : ∀ c m, inferredGenotype E c m = (A c m).toNat := by
      intro c m
      unfold inferredGenotype
      by_cases hg : T.anc (T.gain m) (T.leaf c)
      · by_cases hl : ∃ l v, T.loss m l = some v ∧ T.anc v (T.leaf c)
        · obtain ⟨l, v, hlv, hv⟩ := hl
          have hA0 : A c m = false := by
            rw [Bool.eq_false_iff]
            intro h
            exact ((hT c m).1 h).2 l v hlv hv
          have hsum : ∑ l', ((E c (m, some l')).toNat : ℤ) = 1 := by
            rw [Finset.sum_eq_single l]
            · rw [hE1, decide_eq_true ⟨v, hlv, hv⟩]
              rfl
            · intro l' _ hl'
              rw [hE1, decide_eq_false]
              · rfl
              rintro ⟨v', hlv', hv'⟩
              rcases T.anc_total v v' (T.leaf c) hv hv' with h | h
              · exact T.not_anc_loss m l l' v v' (Ne.symm hl') hlv hlv' h
              · exact T.not_anc_loss m l' l v' v hl' hlv' hlv h
            · intro h
              exact absurd (Finset.mem_univ l) h
          rw [hsum, hE0, decide_eq_true hg, hA0]
          rfl
        · have hA1 : A c m = true :=
            (hT c m).2 ⟨hg, fun l v hlv hv => hl ⟨l, v, hlv, hv⟩⟩
          have hsum : ∑ l', ((E c (m, some l')).toNat : ℤ) = 0 := by
            refine Finset.sum_eq_zero fun l' _ => ?_
            rw [hE1, decide_eq_false]
            · rfl
            rintro ⟨v', hlv', hv'⟩
            exact hl ⟨l', v', hlv', hv'⟩
          rw [hsum, hE0, decide_eq_true hg, hA1]
          rfl
      · have hA0 : A c m = false := by
          rw [Bool.eq_false_iff]
          intro h
          exact hg ((hT c m).1 h).1
        have hsum : ∑ l', ((E c (m, some l')).toNat : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun l' _ => ?_
          rw [hE1, decide_eq_false]
          · rfl
          rintro ⟨v', hlv', hv'⟩
          exact hg (T.anc_trans _ _ _ (T.gain_anc_loss m l' v' hlv').1 hv')
        rw [hsum, hE0, decide_eq_false hg, hA0]
        rfl
    refine ⟨E, ?_, ?_, fun c m => ⟨fun b hb => by rw [hF, hA c m b hb], fun _ => by
      rw [hF]
      positivity⟩⟩
    · rintro c ⟨m, o⟩ b h
      unfold extendedMatrix at h
      split_ifs at h with hM
      have hc := (hT c m).1 (hA c m true hM)
      cases o with
      | none =>
        cases h
        exact decide_eq_true hc.1
      | some l =>
        cases h
        refine decide_eq_false ?_
        rintro ⟨v, hlv, hv⟩
        exact hc.2 l v hlv hv
    · refine (hasPerfectPhylogeny_iff_forall_not_conflict E).2
        (not_conflict_of_clusters T.toRootedTree T.leaf E fun p => ?_)
      obtain ⟨m, o⟩ := p
      cases o with
      | none => exact Or.inl ⟨T.gain m, fun c => by rw [hE0, decide_eq_true_iff]⟩
      | some l =>
        cases hl : T.loss m l with
        | none =>
          refine Or.inr fun c => ?_
          rw [hE1, decide_eq_false]
          rintro ⟨v, hlv, -⟩
          rw [hl] at hlv
          cases hlv
        | some v =>
          refine Or.inl ⟨v, fun c => ?_⟩
          rw [hE1, decide_eq_true_iff]
          constructor
          · rintro ⟨v', hlv', hv'⟩
            rw [hl] at hlv'
            cases hlv'
            exact hv'
          · exact fun hv => ⟨v, hl, hv⟩
  · rintro ⟨E, hE, hPP, hEq⟩
    have hNC := (hasPerfectPhylogeny_iff_forall_not_conflict E).1 hPP
    have hle : ∀ c m, ∑ l, ((E c (m, some l)).toNat : ℤ) ≤ (E c (m, none)).toNat := by
      intro c m
      have h0 : 0 ≤ inferredGenotype E c m := by
        cases h : M c m with
        | none => exact (hEq c m).2 h
        | some b =>
          rw [(hEq c m).1 b h]
          positivity
      unfold inferredGenotype at h0
      linarith
    have hsub : ∀ c m l, E c (m, some l) = true → E c (m, none) = true := by
      intro c m l hl
      have h1 : ((E c (m, some l)).toNat : ℤ) ≤ ∑ l', ((E c (m, some l')).toNat : ℤ) :=
        Finset.single_le_sum (f := fun l' => ((E c (m, some l')).toNat : ℤ))
          (fun _ _ => by positivity) (Finset.mem_univ l)
      have h2 := hle c m
      rw [hl] at h1
      cases h : E c (m, none)
      · rw [h] at h2
        simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero] at h1 h2
        linarith
      · rfl
    have hdisj : ∀ c m l l', l ≠ l' → E c (m, some l) = true → E c (m, some l') = true →
        False := by
      intro c m l l' hll' hl hl'
      have h1 : ∑ x ∈ {l, l'}, ((E c (m, some x)).toNat : ℤ) ≤
          ∑ x, ((E c (m, some x)).toNat : ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => by positivity)
      rw [Finset.sum_pair hll', hl, hl'] at h1
      have h2 := hle c m
      have h3 : ((E c (m, none)).toNat : ℤ) ≤ 1 := by exact_mod_cast Bool.toNat_le _
      simp only [Bool.toNat_true, Nat.cast_one] at h1
      linarith
    let A : C → Mu → Bool := fun c m => E c (m, none) && decide (∀ l, E c (m, some l) = false)
    refine ⟨A, ?_, ?_⟩
    · intro c m b hb
      have hF := (hEq c m).1 b hb
      unfold inferredGenotype at hF
      by_cases hall : ∀ l, E c (m, some l) = false
      · have hs : ∑ l, ((E c (m, some l)).toNat : ℤ) = 0 :=
          Finset.sum_eq_zero fun l _ => by rw [hall l]; rfl
        rw [hs, sub_zero] at hF
        have hb' : E c (m, none) = b := by
          cases h : E c (m, none) <;> cases b <;> rw [h] at hF <;> simp at hF ⊢
        change (E c (m, none) && decide (∀ l, E c (m, some l) = false)) = b
        rw [hb', decide_eq_true hall, Bool.and_true]
      · obtain ⟨l, hl⟩ := not_forall.mp hall
        have hl' : E c (m, some l) = true := by simpa using hl
        have h1 : ((E c (m, some l)).toNat : ℤ) ≤ ∑ l', ((E c (m, some l')).toNat : ℤ) :=
          Finset.single_le_sum (f := fun l' => ((E c (m, some l')).toNat : ℤ))
            (fun _ _ => by positivity) (Finset.mem_univ l)
        rw [hl'] at h1
        rw [hsub c m l hl'] at hF
        change (E c (m, none) && decide (∀ l, E c (m, some l) = false)) = b
        rw [decide_eq_false hall, Bool.and_false]
        cases b
        · rfl
        · simp only [Bool.toNat_true, Nat.cast_one] at hF h1
          linarith
    · obtain ⟨f, hf⟩ := Countable.exists_injective_nat Mu
      let r : Mu × Option (Fin k) → ℕ := fun p => Nat.pair (f p.1) (p.2.elim 0 fun l => l.val + 1)
      have hr : Function.Injective r := by
        rintro ⟨m, o⟩ ⟨m', o'⟩ h
        obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp h
        obtain rfl := hf h1
        cases o with
        | none =>
          cases o' with
          | none => rfl
          | some l' => exact absurd h2 (Nat.succ_ne_zero _).symm
        | some l =>
          cases o' with
          | none => exact absurd h2 (Nat.succ_ne_zero _)
          | some l' =>
            have : l = l' := Fin.ext (Nat.succ_injective h2)
            rw [this]
      have hr' : ∀ m (l : Fin k), r (m, none) < r (m, some l) := fun m l =>
        Nat.pair_lt_pair_right _ (Nat.succ_pos _)
      refine ⟨Option ((Mu × Option (Fin k)) ⊕ C), inferInstance,
        { toRootedTree := laminarTree E r hr (nested_of_not_conflict hNC)
          leaf := fun c => some (.inr c)
          gain := fun m => some (.inl (m, none))
          loss := fun m l =>
            if ∃ c, E c (m, some l) = true then some (some (.inl (m, some l))) else none
          eq_of_anc_leaf := treeAnc_leaf E r
          gain_ne_root := fun _ => Option.some_ne_none _
          gain_anc_loss := ?_
          not_anc_loss := ?_ }, ?_⟩
      · intro m l v hv
        split_ifs at hv with hne
        cases hv
        refine ⟨Or.inr ⟨hne, fun c hc => hsub c m l hc, fun _ => hr' m l⟩, ?_⟩
        simp
      · intro m l l' v v' hll' hv hv' h
        split_ifs at hv hv' with h₁ h₂
        cases hv
        cases hv'
        rcases h with h | h
        · simp only [Prod.mk.injEq, Option.some.injEq, true_and] at h
          exact hll' h
        · obtain ⟨c, hc⟩ := h.1
          exact hdisj c m l l' hll' (h.2.1 c hc) hc
      · intro c m
        change (E c (m, none) && decide (∀ l, E c (m, some l) = false)) = true ↔
          E c (m, none) = true ∧ ∀ l v, (if ∃ c, E c (m, some l) = true then
            some (some (.inl (m, some l))) else none) = some v →
              ¬ treeAnc E r v (some (.inr c))
        rw [Bool.and_eq_true, decide_eq_true_iff]
        refine and_congr Iff.rfl ⟨fun hall l v hv hanc => ?_, fun h l => ?_⟩
        · split_ifs at hv with hne
          cases hv
          have hcl : E c (m, some l) = true := hanc
          rw [hall l] at hcl
          exact Bool.false_ne_true hcl
        · by_contra hne
          have ht : E c (m, some l) = true := by simpa using hne
          have hex : ∃ c', E c' (m, some l) = true := ⟨c, ht⟩
          exact h l (some (.inl (m, some l))) (by simp only [hex, ite_true]) ht

/-! ### The maximum-likelihood ILP -/

/-- **Conflict-indicator constraints of the ILP.** Binary indicators `B(p, q, a, b)` for the
configurations `(a, b) ∈ {(0,1), (1,0), (1,1)}` of a pair of columns `p, q` of a complete
binary matrix `E` satisfy, for every row `c`,
`B(p, q, 0, 1) ≥ E[c, q] - E[c, p]` (Eq. (7)), `B(p, q, 1, 0) ≥ E[c, p] - E[c, q]` (Eq. (8)),
`B(p, q, 1, 1) ≥ E[c, p] + E[c, q] - 1` (Eq. (9)), and
`B(p, q, 0, 1) + B(p, q, 1, 0) + B(p, q, 1, 1) ≤ 2` (Eq. (10)). The value `B(p, q, 0, 0)` does
not occur in the constraints.

Source: S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, “The ILP
formulation”, Eqs. (7)–(10), https://doi.org/10.1186/s12859-020-03736-7. -/
def ConflictIndicators (E : C → P → Bool) (B : P → P → Bool → Bool → Bool) : Prop :=
  (∀ c p q, ((E c q).toNat : ℤ) - (E c p).toNat ≤ (B p q false true).toNat) ∧
    (∀ c p q, ((E c p).toNat : ℤ) - (E c q).toNat ≤ (B p q true false).toNat) ∧
    (∀ c p q, ((E c p).toNat : ℤ) + (E c q).toNat - 1 ≤ (B p q true true).toNat) ∧
    ∀ p q, (B p q false true).toNat + (B p q true false).toNat + (B p q true true).toNat ≤ 2

/-- **The conflict-indicator constraints exclude exactly the conflicting column pairs.** For a
complete binary matrix `E`, binary indicators `B(p, q, a, b)` with, for every pair of columns
`p, q` and every row `c`, `B(p, q, 0, 1) ≥ E[c, q] - E[c, p]`, `B(p, q, 1, 0) ≥ E[c, p] - E[c, q]`,
`B(p, q, 1, 1) ≥ E[c, p] + E[c, q] - 1` and `B(p, q, 0, 1) + B(p, q, 1, 0) + B(p, q, 1, 1) ≤ 2`
(`ConflictIndicators`) exist iff no two columns show all of `(0,1)`, `(1,0)` and `(1,1)`.

Source: S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, “The ILP
formulation”, Eqs. (7)–(10) and the remark that `p` and `q` conflict iff the three indicators
sum to `3`, https://doi.org/10.1186/s12859-020-03736-7. -/
theorem exists_conflictIndicators_iff_forall_not_conflict (E : C → P → Bool) :
    (∃ B, ConflictIndicators E B) ↔ ∀ p q, ¬ Conflict E p q := by
  classical
  constructor
  · rintro ⟨B, h7, h8, h9, h10⟩ p q ⟨⟨c₁, h₁p, h₁q⟩, ⟨c₂, h₂p, h₂q⟩, ⟨c₃, h₃p, h₃q⟩⟩
    have a := h7 c₁ p q
    have b := h8 c₂ p q
    have c := h9 c₃ p q
    have d := h10 p q
    rw [h₁p, h₁q] at a
    rw [h₂p, h₂q] at b
    rw [h₃p, h₃q] at c
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero] at a b c
    omega
  · intro h
    refine ⟨fun p q a b => decide (∃ c, E c p = a ∧ E c q = b), ?_, ?_, ?_, ?_⟩
    · intro c p q
      dsimp only
      by_cases hb : ∃ c', E c' p = false ∧ E c' q = true
      · rw [decide_eq_true hb]
        cases E c p <;> cases E c q <;> simp
      · rw [decide_eq_false hb]
        cases hp : E c p <;> cases hq : E c q
        all_goals first | exact (hb ⟨c, hp, hq⟩).elim | simp
    · intro c p q
      dsimp only
      by_cases hb : ∃ c', E c' p = true ∧ E c' q = false
      · rw [decide_eq_true hb]
        cases E c p <;> cases E c q <;> simp
      · rw [decide_eq_false hb]
        cases hp : E c p <;> cases hq : E c q
        all_goals first | exact (hb ⟨c, hp, hq⟩).elim | simp
    · intro c p q
      dsimp only
      by_cases hb : ∃ c', E c' p = true ∧ E c' q = true
      · rw [decide_eq_true hb]
        cases E c p <;> cases E c q <;> simp
      · rw [decide_eq_false hb]
        cases hp : E c p <;> cases hq : E c q
        all_goals first | exact (hb ⟨c, hp, hq⟩).elim | simp
    · intro p q
      dsimp only
      have hc := h p q
      unfold Conflict at hc
      by_cases h₁ : ∃ c, E c p = false ∧ E c q = true <;>
        by_cases h₂ : ∃ c, E c p = true ∧ E c q = false <;>
        by_cases h₃ : ∃ c, E c p = true ∧ E c q = true <;>
        simp [h₁, h₂, h₃] at hc ⊢

/-- **Conflict indicators and directed perfect phylogenies.** A complete binary matrix `E` with
finitely many rows and columns admits binary indicators `B(p, q, a, b)` with, for all columns
`p, q` and rows `c`, `B(p, q, 0, 1) ≥ E[c, q] - E[c, p]`, `B(p, q, 1, 0) ≥ E[c, p] - E[c, q]`,
`B(p, q, 1, 1) ≥ E[c, p] + E[c, q] - 1` and `B(p, q, 0, 1) + B(p, q, 1, 0) + B(p, q, 1, 1) ≤ 2`
(`ConflictIndicators`) iff it has a directed perfect phylogeny.

Source: S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, “The model
of evolution” (directed perfect phylogeny iff no conflicting pair of columns) and “The ILP
formulation”, Eqs. (7)–(10), https://doi.org/10.1186/s12859-020-03736-7. -/
theorem exists_conflictIndicators_iff_hasPerfectPhylogeny [Finite C] [Finite P]
    (E : C → P → Bool) : (∃ B, ConflictIndicators E B) ↔ HasPerfectPhylogeny E :=
  (exists_conflictIndicators_iff_forall_not_conflict E).trans
    (hasPerfectPhylogeny_iff_forall_not_conflict E).symm

/-- **Dollo(k) completions through the conflict-indicator constraints.** For an incomplete binary
matrix `M` with finitely many cells and mutations and any `k`, `M` has a completion with a
Dollo(k) phylogeny iff some completion `E` of the extended matrix `M_e` admits binary indicators
`B(p, q, a, b)` with, for all extended columns `p, q` and cells `c`,
`B(p, q, 0, 1) ≥ E[c, q] - E[c, p]`, `B(p, q, 1, 0) ≥ E[c, p] - E[c, q]`,
`B(p, q, 1, 1) ≥ E[c, p] + E[c, q] - 1` and `B(p, q, 0, 1) + B(p, q, 1, 0) + B(p, q, 1, 1) ≤ 2`
(`ConflictIndicators`), and the inferred genotypes `F(c, m) = E[c, m⁺] - ∑ₗ E[c, m⁻ₗ]` satisfy
`F(c, m) = M[c, m]` on known entries and `F(c, m) ≥ 0` on missing ones.

Source: S. Ciccolella et al., *gpps: an ILP-based approach for inferring cancer progression with
mutation losses from single cell data*, BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods,
Proposition 1 and “The ILP formulation”, Eqs. (4) and (7)–(10),
https://doi.org/10.1186/s12859-020-03736-7. -/
theorem exists_completion_hasDolloPhylogeny_iff_conflictIndicators [Finite C] [Finite Mu]
    (k : ℕ) (M : C → Mu → Option Bool) :
    (∃ A, IsCompletion M A ∧ HasDolloPhylogeny k A) ↔
      ∃ E B, IsCompletion (extendedMatrix k M) E ∧ ConflictIndicators E B ∧
        ∀ c m, (∀ b, M c m = some b → inferredGenotype E c m = b.toNat) ∧
          (M c m = none → 0 ≤ inferredGenotype E c m) := by
  rw [exists_completion_hasDolloPhylogeny_iff]
  constructor
  · rintro ⟨E, hE, hPP, hF⟩
    obtain ⟨B, hB⟩ := (exists_conflictIndicators_iff_hasPerfectPhylogeny E).2 hPP
    exact ⟨E, B, hE, hB, hF⟩
  · rintro ⟨E, B, hE, hB, hF⟩
    exact ⟨E, hE, (exists_conflictIndicators_iff_hasPerfectPhylogeny E).1 ⟨B, hB⟩, hF⟩

/-- **Observation likelihood with sequencing noise.** For false-negative rate `α`,
false-positive rate `β`, observed value `i` and inferred genotype `f`,
`w = (1 - α) f + β (1 - f)` if `i = 1` (Eq. (5)) and `w = α f + (1 - β) (1 - f)` if `i = 0`
(Eq. (6)).

Source: S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, “The ILP
formulation”, Eqs. (5)–(6), https://doi.org/10.1186/s12859-020-03736-7. -/
noncomputable def emission (α β : ℝ) (i : Bool) (f : ℝ) : ℝ :=
  if i then (1 - α) * f + β * (1 - f) else α * f + (1 - β) * (1 - f)

/-- **The log-likelihood of a binary genotype is linear in it.** For all real `α, β` and
`f ∈ {0, 1}`,
`log w(1, f) = log β + (log (1 - α) - log β) f` and
`log w(0, f) = log (1 - β) + (log α - log (1 - β)) f`, where `w` is `emission α β` and
`log` is Lean's total logarithm.

Source: S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, “The ILP
formulation”: since `F(c, m)` is binary, `log w(c, m)` is replaced by a linear function of
`F(c, m)`, https://doi.org/10.1186/s12859-020-03736-7. -/
theorem log_emission_eq_linear (α β : ℝ) {f : ℝ} (hf : f = 0 ∨ f = 1) :
    Real.log (emission α β true f) = Real.log β + (Real.log (1 - α) - Real.log β) * f ∧
      Real.log (emission α β false f) =
        Real.log (1 - β) + (Real.log α - Real.log (1 - β)) * f := by
  rcases hf with rfl | rfl
  · simp [emission]
  · simp [emission]

/-- **Log-likelihood objective of the ILP.** For noise rates `α, β`, an incomplete observed
matrix `I` and a complete extended matrix `E`,
`∑_((c, m) ∈ K) log w(c, m)`, where `K` is the set of known entries of `I` and
`w(c, m) = emission α β (I c m) (F(c, m))` with `F` the inferred genotype; unknown entries
contribute nothing.

Source: S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, Eqs. (1)–(2)
(“the values of the unknown entries of the input matrix do not factor into the objective
function”) and “The ILP formulation”, Eqs. (3)–(6), https://doi.org/10.1186/s12859-020-03736-7.
-/
noncomputable def logLikelihood [Fintype C] [Fintype Mu] (α β : ℝ) (I : C → Mu → Option Bool)
    (E : C → Mu × Option (Fin k) → Bool) : ℝ :=
  ∑ c, ∑ m, (I c m).elim 0 fun i => Real.log (emission α β i (inferredGenotype E c m))

/-- **The ILP objective is linear in the inferred genotypes.** If every inferred genotype
`F(c, m)` is nonnegative (hence in `{0, 1}`), the log-likelihood equals
`∑_((c, m) ∈ K) (a(c, m) + b(c, m) F(c, m))` with `a = log β`, `b = log (1 - α) - log β` where
`I c m = 1` and `a = log (1 - β)`, `b = log α - log (1 - β)` where `I c m = 0`.

Source: S. Ciccolella et al., BMC Bioinformatics 21 (Suppl. 1) (2020), 413, Methods, “The ILP
formulation”, Eqs. (3)–(6), https://doi.org/10.1186/s12859-020-03736-7. -/
theorem logLikelihood_eq_linear [Fintype C] [Fintype Mu] (α β : ℝ) (I : C → Mu → Option Bool)
    (E : C → Mu × Option (Fin k) → Bool) (hF : ∀ c m, 0 ≤ inferredGenotype E c m) :
    logLikelihood α β I E = ∑ c, ∑ m, (I c m).elim 0 fun i =>
      if i then Real.log β + (Real.log (1 - α) - Real.log β) * inferredGenotype E c m
      else Real.log (1 - β) + (Real.log α - Real.log (1 - β)) * inferredGenotype E c m := by
  unfold logLikelihood
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ => ?_
  have hb : ((inferredGenotype E c m : ℤ) : ℝ) = 0 ∨ ((inferredGenotype E c m : ℤ) : ℝ) = 1 := by
    rcases (inferredGenotype_eq_zero_or_one_iff E c m).2 (hF c m) with h | h
    · exact Or.inl (by rw [h]; simp)
    · exact Or.inr (by rw [h]; simp)
  cases I c m with
  | none => rfl
  | some i =>
    cases i
    · exact (log_emission_eq_linear α β hb).2
    · exact (log_emission_eq_linear α β hb).1

end Domains.Biology.CancerGenomics.DolloReduction
