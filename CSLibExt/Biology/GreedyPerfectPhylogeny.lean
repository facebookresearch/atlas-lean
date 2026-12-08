/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Basic

/-! # Greedy reconstruction of zero-root perfect phylogenies

Greedy most-frequent-mutation splitting recovers a zero-root perfect phylogeny:
carrier sets of mutations, eligible mutations, greedy runs as cluster families,
edges and most recent common ancestors in a cluster family, state assignments,
zero-root perfect phylogenies and MRCA placement of mutations.

Main result: `greedy_isZeroRootPerfectPhylogeny`.

Source: M. G. Jones et al., "Inference of single-cell phylogenies from lineage tracing data
using Cassiopeia", Genome Biology 21 (2020), 92, Methods, Definition 1, Lemma 1 and Theorem 1,
https://doi.org/10.1186/s13059-020-02000-8.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.GreedyPerfectPhylogenyWanted

open Cslib.Bioinformatics.Phylogenetics.Splits

/-- The cells in `A` carrying the character-state pair `q`. -/
def carriers {C S : Type} [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (A : Finset C) (q : Fin k × S) : Finset C :=
  A.filter fun c => M c q.1 = q.2

/-- An edited state carried by some but not all cells of the current subset. -/
def IsEligible {C S : Type} [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (A : Finset C) (q : Fin k × S) : Prop :=
  q.2 ≠ s₀ ∧ (carriers M A q).Nonempty ∧ carriers M A q ≠ A

/-- A complete greedy run, represented by its clusters. Identical rows give a star, which is
a single leaf on a singleton; otherwise a most frequent eligible mutation splits the cells,
and both recursive outputs are joined under a new root. Maximizing ties are unrestricted. -/
inductive GreedyRun {C S : Type} [DecidableEq C] [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) : Finset C → Finset (Finset C) → Prop
  | star (A : Finset C) (hne : A.Nonempty)
      (hsame : ∀ c ∈ A, ∀ d ∈ A, M c = M d) :
      GreedyRun M s₀ A (insert A (A.image fun c => {c}))
  | split (A : Finset C) (q : Fin k × S) (H₁ H₂ : Finset (Finset C))
      (hq : IsEligible M s₀ A q)
      (hmax : ∀ q', IsEligible M s₀ A q' →
        (carriers M A q').card ≤ (carriers M A q).card)
      (h₁ : GreedyRun M s₀ (carriers M A q) H₁)
      (h₂ : GreedyRun M s₀ (A \ carriers M A q) H₂) :
      GreedyRun M s₀ A (insert A (H₁ ∪ H₂))

/-- The directed edge from the parent cluster `P` to its immediate child `D`. -/
def IsEdge {C : Type} (H : Finset (Finset C)) (P D : Finset C) : Prop :=
  P ∈ H ∧ D ∈ H ∧ D ⊂ P ∧ ∀ E ∈ H, D ⊂ E → P ⊆ E

/-- `D` is the most recent common ancestor of the nonempty leaf set `A`. -/
def IsMrca {C : Type} (H : Finset (Finset C)) (A D : Finset C) : Prop :=
  A.Nonempty ∧ D ∈ H ∧ A ⊆ D ∧ ∀ E ∈ H, A ⊆ E → D ⊆ E

/-- States on the cluster vertices: the root is unedited, leaves have the matrix rows, an
edited character keeps its state at every descendant, and each mutation arises on at most
one directed edge. Multiple mutations may label the same edge. -/
def ValidStates {C S : Type} [Fintype C] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (H : Finset (Finset C))
    (σ : Finset C → Fin k → S) : Prop :=
  (∀ i, σ Finset.univ i = s₀) ∧
    (∀ c i, σ {c} i = M c i) ∧
    (∀ P ∈ H, ∀ D ∈ H, D ⊆ P → ∀ i, σ P i ≠ s₀ → σ D i = σ P i) ∧
    ∀ (q : Fin k × S), q.2 ≠ s₀ → ∀ P D P' D',
      IsEdge H P D → σ P q.1 = s₀ → σ D q.1 = q.2 →
      IsEdge H P' D' → σ P' q.1 = s₀ → σ D' q.1 = q.2 → P = P' ∧ D = D'

/-- A zero-root perfect phylogeny for the matrix `M` with unedited state `s₀`: `H` is a
hierarchy on the cells (`IsHierarchy Finset.univ H`), and some assignment `σ` of states to its
clusters satisfies `ValidStates M s₀ H σ` (the root unedited, the leaves the rows of `M`, an
edited character keeping its state at every descendant, each mutation arising on at most one
edge). The nodes are clusters, leaves are singletons, and edges are immediate strict
inclusions, so internal nodes have at least two children and there is no edge above the root. -/
def IsZeroRootPerfectPhylogeny {C S : Type} [Fintype C] [DecidableEq C] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (H : Finset (Finset C)) : Prop :=
  IsHierarchy Finset.univ H ∧ ∃ σ, ValidStates M s₀ H σ

/-- Each observed mutation is placed on the edge above its carriers' MRCA. -/
def MrcaPlacement {C S : Type} [Fintype C] [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (H : Finset (Finset C))
    (σ : Finset C → Fin k → S) : Prop :=
  ∀ (q : Fin k × S), q.2 ≠ s₀ → (carriers M Finset.univ q).Nonempty →
    ∃ P D, IsEdge H P D ∧ IsMrca H (carriers M Finset.univ q) D ∧
      σ P q.1 = s₀ ∧ σ D q.1 = q.2

/-- Membership in a carrier set. -/
private theorem mem_carriers {C S : Type} [DecidableEq S] {k : ℕ}
    {M : C → Fin k → S} {A : Finset C} {q : Fin k × S} {x : C} :
    x ∈ carriers M A q ↔ x ∈ A ∧ M x q.1 = q.2 :=
  Finset.mem_filter

/-- Carriers in `A` lie in `A`. -/
private theorem carriers_subset {C S : Type} [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (A : Finset C) (q : Fin k × S) : carriers M A q ⊆ A :=
  Finset.filter_subset _ _

/-- Carriers in `A` are among the whole-matrix carriers. -/
private theorem carriers_subset_univ {C S : Type} [DecidableEq S] [Fintype C] {k : ℕ}
    (M : C → Fin k → S) (A : Finset C) (q : Fin k × S) :
    carriers M A q ⊆ carriers M Finset.univ q := by
  intro x hx
  rw [mem_carriers] at hx ⊢
  exact ⟨Finset.mem_univ x, hx.2⟩

/-- On a superset of the whole-matrix carriers, carriers are the whole-matrix ones. -/
private theorem carriers_eq_of_subset {C S : Type} [DecidableEq S] [Fintype C] {k : ℕ}
    (M : C → Fin k → S) (A : Finset C) (q : Fin k × S)
    (hsub : carriers M Finset.univ q ⊆ A) :
    carriers M A q = carriers M Finset.univ q := by
  ext x
  simp only [mem_carriers]
  constructor
  · intro h
    exact ⟨Finset.mem_univ x, h.2⟩
  · intro h
    exact ⟨hsub (mem_carriers.mpr h), h.2⟩

/-- Two nested whole-matrix carriers for one character share their state. -/
private theorem carriers_state_unique {C S : Type} [DecidableEq S] [Fintype C] {k : ℕ}
    (M : C → Fin k → S) (q q' : Fin k × S) (hchar : q.1 = q'.1)
    (hne : (carriers M Finset.univ q).Nonempty)
    (hsub : carriers M Finset.univ q ⊆ carriers M Finset.univ q') : q.2 = q'.2 := by
  obtain ⟨x, hx⟩ := hne
  have hm : M x q.1 = q.2 := (mem_carriers.mp hx).2
  have hm' : M x q'.1 = q'.2 := (mem_carriers.mp (hsub hx)).2
  rw [hchar] at hm
  exact hm.symm.trans hm'

open scoped Classical in
/-- The state of a cluster: the edited state whose carriers cover it, else unedited. -/
private noncomputable def sigma {C S : Type} [DecidableEq S] [Fintype C] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (D : Finset C) (i : Fin k) : S :=
  if h : ∃ s : S, s ≠ s₀ ∧ D ⊆ carriers M Finset.univ (i, s) then Classical.choose h
  else s₀

/-- An edited state assignment comes from a covering carrier set. -/
private theorem sigma_cond_of_ne {C S : Type} [DecidableEq S] [Fintype C] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (D : Finset C) (i : Fin k)
    (hne : sigma M s₀ D i ≠ s₀) : ∃ s : S, s ≠ s₀ ∧ D ⊆ carriers M Finset.univ (i, s) := by
  by_contra hcon
  exact hne (by unfold sigma; exact dite_eq_right hcon)

/-- A cluster lies in the carriers of its assigned state. -/
private theorem sigma_subset {C S : Type} [DecidableEq S] [Fintype C] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (D : Finset C) (i : Fin k)
    (h : ∃ s : S, s ≠ s₀ ∧ D ⊆ carriers M Finset.univ (i, s)) :
    D ⊆ carriers M Finset.univ (i, sigma M s₀ D i) := by
  have heq : sigma M s₀ D i = Classical.choose h := by
    unfold sigma
    exact dite_eq_left h
  rw [heq]
  exact (Classical.choose_spec h).2

/-- A nonempty cluster covered by a carrier set takes that set's state. -/
private theorem sigma_of_subset {C S : Type} [DecidableEq S] [Fintype C] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (D : Finset C) (i : Fin k) (s : S)
    (hne : D.Nonempty) (hsub : D ⊆ carriers M Finset.univ (i, s)) (hs : s ≠ s₀) :
    sigma M s₀ D i = s := by
  have hcond : ∃ s' : S, s' ≠ s₀ ∧ D ⊆ carriers M Finset.univ (i, s') := ⟨s, hs, hsub⟩
  have hch : Classical.choose hcond = s := by
    have hspec := Classical.choose_spec hcond
    obtain ⟨x, hx⟩ := hne
    have hm : M x i = Classical.choose hcond := (mem_carriers.mp (hspec.2 hx)).2
    have hm' : M x i = s := (mem_carriers.mp (hsub hx)).2
    exact hm.symm.trans hm'
  unfold sigma
  rw [dite_eq_left hcond]
  exact hch

/-- Singletons take their matrix row. -/
private theorem sigma_leaf {C S : Type} [DecidableEq S] [Fintype C] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (c : C) (i : Fin k) : sigma M s₀ {c} i = M c i := by
  by_cases h : M c i = s₀
  · have hfalse : ¬∃ s : S, s ≠ s₀ ∧ ({c} : Finset C) ⊆ carriers M Finset.univ (i, s) := by
      intro hcon
      obtain ⟨s, hs, hsub⟩ := hcon
      have hmem : c ∈ carriers M Finset.univ (i, s) := hsub (Finset.mem_singleton_self c)
      have hm : M c i = s := (mem_carriers.mp hmem).2
      exact hs (hm.symm.trans h)
    unfold sigma
    rw [dite_eq_right hfalse]
    exact h.symm
  · have hsub : ({c} : Finset C) ⊆ carriers M Finset.univ (i, M c i) := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact mem_carriers.mpr ⟨Finset.mem_univ c, rfl⟩
    exact sigma_of_subset M s₀ {c} i (M c i) (Finset.singleton_nonempty c) hsub h

/-- A cluster strictly below the root has a parent edge. -/
private theorem parent_exists {C : Type} [Fintype C]
    (H : Finset (Finset C)) (hier : IsHierarchy Finset.univ H) (O : Finset C)
    (hOH : O ∈ H) (hss : O ⊂ Finset.univ) : ∃ P, IsEdge H P O := by
  classical
  have hmem : ∀ C_ ∈ H, C_.Nonempty ∧ C_ ⊆ Finset.univ := hier.2.1
  have hpairs : ∀ C_ ∈ H, ∀ D_ ∈ H, C_ ⊆ D_ ∨ D_ ⊆ C_ ∨ Disjoint C_ D_ := hier.2.2.2
  have hOne : O.Nonempty := (hmem O hOH).1
  have hne : (H.filter fun E => O ⊂ E).Nonempty := by
    refine ⟨Finset.univ, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨hier.1, hss⟩
  obtain ⟨E, hEmem, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [Finset.mem_filter] at hEmem
  refine ⟨E, hEmem.1, hOH, hEmem.2, fun E' hE' hOE' => ?_⟩
  have hE'S : E' ∈ H.filter fun E => O ⊂ E := by
    rw [Finset.mem_filter]
    exact ⟨hE', hOE'⟩
  have hle : E.card ≤ E'.card := hmin E' hE'S
  have hndis : ¬Disjoint E E' := by
    intro hdis
    obtain ⟨x, hx⟩ := hOne
    exact (Finset.disjoint_left.mp hdis (hEmem.2.subset hx) (hOE'.subset hx))
  rcases hpairs E hEmem.1 E' hE' with hsub | hsub | hdis
  · exact hsub
  · have heq : E' = E := Finset.eq_of_subset_of_card_le hsub hle
    subst heq
    exact fun x hx => hx
  · exact absurd hdis hndis

/-- Unpack the phylogeny hypothesis into a hierarchy with states. -/
private theorem phy_unpack {C S : Type} [Fintype C] [DecidableEq C] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (hphy : ∃ H, IsZeroRootPerfectPhylogeny M s₀ H) :
    ∃ H₀ σ₀, IsHierarchy Finset.univ H₀ ∧ ValidStates M s₀ H₀ σ₀ := by
  obtain ⟨H, hH⟩ := hphy
  obtain ⟨σ, hσ⟩ := hH.2
  exact ⟨H, σ, hH.1, hσ⟩

/-- Each carrier sits below a transition edge for its mutation. -/
private theorem transition_edge {C S : Type} [Fintype C] [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (H₀ : Finset (Finset C)) (σ₀ : Finset C → Fin k → S)
    (hier : IsHierarchy Finset.univ H₀) (valid : ValidStates M s₀ H₀ σ₀)
    (q : Fin k × S) (hne₀ : q.2 ≠ s₀) (c : C) (hc : c ∈ carriers M Finset.univ q) :
    ∃ Q' P', P' ∈ H₀ ∧ c ∈ P' ∧ P' ⊆ carriers M Finset.univ q ∧ σ₀ P' q.1 = q.2 ∧
      IsEdge H₀ Q' P' ∧ σ₀ Q' q.1 = s₀ := by
  classical
  have hmc : M c q.1 = q.2 := (mem_carriers.mp hc).2
  have hmem : ∀ C_ ∈ H₀, C_.Nonempty ∧ C_ ⊆ Finset.univ := hier.2.1
  have hsing : ∀ x ∈ Finset.univ, ({x} : Finset C) ∈ H₀ := hier.2.2.1
  have hroot : σ₀ Finset.univ q.1 = s₀ := valid.1 q.1
  have hleaf : ∀ c_ i, σ₀ ({c_} : Finset C) i = M c_ i := valid.2.1
  have hpersist : ∀ P_ ∈ H₀, ∀ D_ ∈ H₀, D_ ⊆ P_ → ∀ i, σ₀ P_ i ≠ s₀ → σ₀ D_ i = σ₀ P_ i :=
    valid.2.2.1
  have hneF : (H₀.filter fun E => c ∈ E ∧ σ₀ E q.1 = q.2).Nonempty := by
    refine ⟨{c}, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨hsing c (Finset.mem_univ c), Finset.mem_singleton_self c, ?_⟩
    rw [hleaf c q.1]
    exact hmc
  obtain ⟨P', hP'mem, hmax⟩ := Finset.exists_max_image _ (fun E => E.card) hneF
  rw [Finset.mem_filter] at hP'mem
  obtain ⟨hP'H, hcP', hσP'⟩ := hP'mem
  have hP'O : P' ⊆ carriers M Finset.univ q := by
    intro d hd
    have hdU : d ∈ Finset.univ := (hmem P' hP'H).2 hd
    have hσd : σ₀ ({d} : Finset C) q.1 = σ₀ P' q.1 :=
      hpersist P' hP'H {d} (hsing d hdU) (Finset.singleton_subset_iff.mpr hd) q.1
        (by rw [hσP']; exact hne₀)
    rw [hleaf d q.1, hσP'] at hσd
    exact mem_carriers.mpr ⟨Finset.mem_univ d, hσd⟩
  have hP'une : P' ≠ Finset.univ := by
    intro heq
    rw [heq, hroot] at hσP'
    exact hne₀ hσP'.symm
  have hP'ss : P' ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨(hmem P' hP'H).2, hP'une⟩
  obtain ⟨Q', hQ'edge⟩ := parent_exists H₀ hier P' hP'H hP'ss
  obtain ⟨hQ'H, hP'H', hP'Q'ss, himm⟩ := hQ'edge
  have hσQ' : σ₀ Q' q.1 = s₀ := by
    by_cases hcon : σ₀ Q' q.1 = s₀
    · exact hcon
    · have hσQ'j : σ₀ Q' q.1 = q.2 := by
        have hpp : σ₀ P' q.1 = σ₀ Q' q.1 :=
          hpersist Q' hQ'H P' hP'H (hP'Q'ss.subset) q.1 hcon
        rw [hσP'] at hpp
        exact hpp.symm
      have hQ'mem : Q' ∈ H₀.filter fun E => c ∈ E ∧ σ₀ E q.1 = q.2 := by
        rw [Finset.mem_filter]
        exact ⟨hQ'H, hP'Q'ss.subset hcP', hσQ'j⟩
      have hle : Q'.card ≤ P'.card := hmax Q' hQ'mem
      have hlt : P'.card < Q'.card := Finset.card_lt_card hP'Q'ss
      omega
  exact ⟨Q', P', hP'H, hcP', hP'O, hσP', ⟨hQ'H, hP'H', hP'Q'ss, himm⟩, hσQ'⟩

/-- Given a zero-root perfect phylogeny, nonempty whole-matrix carriers of edited states
are phylogeny clusters strictly below the root. -/
private theorem phy_carriers_mem {C S : Type} [Fintype C] [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (H₀ : Finset (Finset C)) (σ₀ : Finset C → Fin k → S)
    (hier : IsHierarchy Finset.univ H₀) (valid : ValidStates M s₀ H₀ σ₀)
    (q : Fin k × S) (hne₀ : q.2 ≠ s₀) (hOne : (carriers M Finset.univ q).Nonempty) :
    carriers M Finset.univ q ∈ H₀ ∧ σ₀ (carriers M Finset.univ q) q.1 = q.2 ∧
      carriers M Finset.univ q ≠ Finset.univ := by
  obtain ⟨c, hc⟩ := hOne
  obtain ⟨Q', P', hP'H, hcP', hP'O, hσP', hQ'edge, hσQ'⟩ :=
    transition_edge M s₀ H₀ σ₀ hier valid q hne₀ c hc
  have hOP' : carriers M Finset.univ q ⊆ P' := by
    intro c' hc'
    obtain ⟨Q'', P'', hP''H, hc'P'', hP''O, hσP'', hQ''edge, hσQ''⟩ :=
      transition_edge M s₀ H₀ σ₀ hier valid q hne₀ c' hc'
    have huniq := valid.2.2.2 q hne₀ Q' P' Q'' P'' hQ'edge hσQ' hσP' hQ''edge hσQ'' hσP''
    rw [huniq.2]
    exact hc'P''
  have hOP'eq : carriers M Finset.univ q = P' := subset_antisymm hOP' hP'O
  refine ⟨?_, ?_, ?_⟩
  · rw [hOP'eq]
    exact hP'H
  · rw [hOP'eq]
    exact hσP'
  · intro heq
    have hσO : σ₀ (carriers M Finset.univ q) q.1 = q.2 := by
      rw [hOP'eq]
      exact hσP'
    rw [heq] at hσO
    exact hne₀ (hσO.symm.trans (valid.1 q.1))

/-- If the matrix admits a zero-root perfect phylogeny, the nonempty whole-matrix carriers
of edited states are laminar. -/
private theorem phy_laminar {C S : Type} [Fintype C] [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (H₀ : Finset (Finset C)) (σ₀ : Finset C → Fin k → S)
    (hier : IsHierarchy Finset.univ H₀) (valid : ValidStates M s₀ H₀ σ₀)
    (q q' : Fin k × S) (hne₀ : q.2 ≠ s₀) (hOne : (carriers M Finset.univ q).Nonempty)
    (hne₀' : q'.2 ≠ s₀) (hOne' : (carriers M Finset.univ q').Nonempty) :
    carriers M Finset.univ q ⊆ carriers M Finset.univ q' ∨
      carriers M Finset.univ q' ⊆ carriers M Finset.univ q ∨
      Disjoint (carriers M Finset.univ q) (carriers M Finset.univ q') :=
  hier.2.2.2 _ (phy_carriers_mem M s₀ H₀ σ₀ hier valid q hne₀ hOne).1 _
    (phy_carriers_mem M s₀ H₀ σ₀ hier valid q' hne₀' hOne').1

/-- Distinct rows yield an eligible mutation. -/
private theorem eligible_of_ne {C S : Type} [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (A : Finset C) (c d : C)
    (hc : c ∈ A) (hd : d ∈ A) (hne : M c ≠ M d) : ∃ q, IsEligible M s₀ A q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  by_cases hci : M c i = s₀
  · have hdi : M d i ≠ s₀ := by
      intro heq
      exact hi (hci.trans heq.symm)
    refine ⟨(i, M d i), hdi, ⟨d, ?_⟩, ?_⟩
    · rw [mem_carriers]
      exact ⟨hd, rfl⟩
    · intro hcon
      have hcA : c ∈ carriers M A (i, M d i) := by
        rw [hcon]
        exact hc
      rw [mem_carriers] at hcA
      exact hi hcA.2
  · refine ⟨(i, M c i), hci, ⟨c, ?_⟩, ?_⟩
    · rw [mem_carriers]
      exact ⟨hc, rfl⟩
    · intro hcon
      have hdA : d ∈ carriers M A (i, M c i) := by
        rw [hcon]
        exact hd
      rw [mem_carriers] at hdA
      exact hi hdA.2.symm

/-- A most frequent eligible mutation exists. -/
private theorem exists_max_eligible {C S : Type} [DecidableEq S]
    {k : ℕ} (M : C → Fin k → S) (s₀ : S) (A : Finset C)
    (hex : ∃ q, IsEligible M s₀ A q) :
    ∃ q, IsEligible M s₀ A q ∧
      ∀ q', IsEligible M s₀ A q' → (carriers M A q').card ≤ (carriers M A q).card := by
  classical
  have hobs : ∀ q', IsEligible M s₀ A q' →
      q' ∈ (A ×ˢ Finset.univ).image fun p : C × Fin k => (p.2, M p.1 p.2) := by
    intro q' hq'
    obtain ⟨c, hc⟩ := hq'.2.1
    rw [mem_carriers] at hc
    obtain ⟨hcA, hmc⟩ := hc
    have hpair : (c, q'.1) ∈ A ×ˢ Finset.univ := by
      rw [Finset.mem_product]
      exact ⟨hcA, Finset.mem_univ q'.1⟩
    have himg := Finset.mem_image_of_mem (fun p : C × Fin k => (p.2, M p.1 p.2)) hpair
    have hqeq : (q'.1, M c q'.1) = q' := by
      have h1 : (q'.1, M c q'.1) = (q'.1, q'.2) := by rw [hmc]
      rw [h1]
    rw [← hqeq]
    exact himg
  obtain ⟨q₀, hq₀⟩ := hex
  have hneE : (((A ×ˢ Finset.univ).image fun p : C × Fin k => (p.2, M p.1 p.2)).filter
      fun q => IsEligible M s₀ A q).Nonempty := by
    refine ⟨q₀, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨hobs q₀ hq₀, hq₀⟩
  obtain ⟨q, hqmem, hmax⟩ := Finset.exists_max_image _ (fun q => (carriers M A q).card) hneE
  rw [Finset.mem_filter] at hqmem
  refine ⟨q, hqmem.2, fun q' hq' => ?_⟩
  have hmem : q' ∈ (((A ×ˢ Finset.univ).image fun p : C × Fin k => (p.2, M p.1 p.2)).filter
      fun q => IsEligible M s₀ A q) := by
    rw [Finset.mem_filter]
    exact ⟨hobs q' hq', hq'⟩
  exact hmax q' hmem

/-- Greedy splitting completes on every nonempty subset. -/
private theorem greedy_complete {C S : Type} [DecidableEq C] [DecidableEq S]
    {k : ℕ} (M : C → Fin k → S) (s₀ : S) (A : Finset C) (hA : A.Nonempty) :
    ∃ H, GreedyRun M s₀ A H := by
  classical
  suffices h : ∀ n A, A.card ≤ n → A.Nonempty → ∃ H, GreedyRun M s₀ A H by
    exact h A.card A le_rfl hA
  intro n
  induction n with
  | zero =>
    intro A hle hA'
    have h0 : A.card = 0 := by omega
    have hA0 : A = ∅ := Finset.card_eq_zero.mp h0
    rw [hA0] at hA'
    exact absurd hA' Finset.not_nonempty_empty
  | succ n IH =>
    intro A hle hA'
    by_cases hsame : ∀ c ∈ A, ∀ d ∈ A, M c = M d
    · exact ⟨_, GreedyRun.star A hA' hsame⟩
    · have hex : ∃ c ∈ A, ∃ d ∈ A, M c ≠ M d := by
        by_contra hcon
        apply hsame
        intro c hc d hd
        by_contra hne
        exact hcon ⟨c, hc, d, hd, hne⟩
      obtain ⟨c, hc, d, hd, hne⟩ := hex
      obtain ⟨q₀, hq₀⟩ := eligible_of_ne M s₀ A c d hc hd hne
      obtain ⟨q, hq, hmax⟩ := exists_max_eligible M s₀ A ⟨q₀, hq₀⟩
      have hO'sub : carriers M A q ⊆ A := carriers_subset M A q
      have hO'ss : carriers M A q ⊂ A :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hO'sub, hq.2.2⟩
      have hleO' : (carriers M A q).card ≤ n := by
        have hcard : (carriers M A q).card < A.card := Finset.card_lt_card hO'ss
        omega
      obtain ⟨H₁, h₁⟩ := IH (carriers M A q) hleO' hq.2.1
      have hne2 : (A \ carriers M A q).Nonempty := by
        obtain ⟨x, hxA, hxO⟩ := Finset.exists_of_ssubset hO'ss
        exact ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxO⟩⟩
      have hss2 : A \ carriers M A q ⊂ A := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
        intro he
        obtain ⟨y, hy⟩ := hq.2.1
        have hyA : y ∈ A := hO'sub hy
        have hmem : y ∈ A \ carriers M A q := by
          rw [he]
          exact hyA
        exact (Finset.mem_sdiff.mp hmem).2 hy
      have hle2 : (A \ carriers M A q).card ≤ n := by
        have hcard : (A \ carriers M A q).card < A.card := Finset.card_lt_card hss2
        omega
      obtain ⟨H₂, h₂⟩ := IH (A \ carriers M A q) hle2 hne2
      exact ⟨_, GreedyRun.split A q H₁ H₂ hq hmax h₁ h₂⟩

/-- Greedy clusters form a hierarchy on the split subset. -/
private theorem run_hierarchy {C S : Type} [DecidableEq C] [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (A : Finset C) (H : Finset (Finset C))
    (h : GreedyRun M s₀ A H) :
    A ∈ H ∧ (∀ D ∈ H, D.Nonempty ∧ D ⊆ A) ∧ (∀ x ∈ A, ({x} : Finset C) ∈ H) ∧
      (∀ C_ ∈ H, ∀ D_ ∈ H, C_ ⊆ D_ ∨ D_ ⊆ C_ ∨ Disjoint C_ D_) := by
  induction h with
  | star A hne hsame =>
    refine ⟨Finset.mem_insert.mpr (Or.inl rfl), ?_, ?_, ?_⟩
    · intro D hD
      rw [Finset.mem_insert, Finset.mem_image] at hD
      rcases hD with rfl | ⟨x, hx, rfl⟩
      · exact ⟨hne, fun x hx => hx⟩
      · exact ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hx⟩
    · intro x hx
      rw [Finset.mem_insert]
      exact Or.inr (Finset.mem_image_of_mem _ hx)
    · intro C_ hC D_ hD
      rw [Finset.mem_insert, Finset.mem_image] at hC hD
      rcases hC with rfl | ⟨x, hx, rfl⟩
      · rcases hD with rfl | ⟨y, hy, rfl⟩
        · exact Or.inl (fun x hx => hx)
        · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hy))
      · rcases hD with rfl | ⟨y, hy, rfl⟩
        · exact Or.inl (Finset.singleton_subset_iff.mpr hx)
        · by_cases hxy : x = y
          · subst hxy
            exact Or.inl (fun x hx => hx)
          · exact Or.inr (Or.inr (Finset.disjoint_singleton.mpr hxy))
  | split A q H₁ H₂ hq hmax h₁ h₂ IH₁ IH₂ =>
    have hO'sub : carriers M A q ⊆ A := carriers_subset M A q
    have hAne : A.Nonempty := by
      obtain ⟨x, hx⟩ := hq.2.1
      exact ⟨x, hO'sub hx⟩
    refine ⟨Finset.mem_insert.mpr (Or.inl rfl), ?_, ?_, ?_⟩
    · intro D hD
      rw [Finset.mem_insert, Finset.mem_union] at hD
      rcases hD with rfl | hD | hD
      · exact ⟨hAne, fun x hx => hx⟩
      · obtain ⟨hne, hsub⟩ := IH₁.2.1 D hD
        exact ⟨hne, fun x hx => hO'sub (hsub hx)⟩
      · obtain ⟨hne, hsub⟩ := IH₂.2.1 D hD
        exact ⟨hne, fun x hx => Finset.sdiff_subset (hsub hx)⟩
    · intro x hx
      by_cases hxO : x ∈ carriers M A q
      · rw [Finset.mem_insert]
        exact Or.inr (Finset.mem_union_left H₂ (IH₁.2.2.1 x hxO))
      · have hxA : x ∈ A \ carriers M A q := Finset.mem_sdiff.mpr ⟨hx, hxO⟩
        rw [Finset.mem_insert]
        exact Or.inr (Finset.mem_union_right H₁ (IH₂.2.2.1 x hxA))
    · intro C_ hC D_ hD
      rw [Finset.mem_insert, Finset.mem_union] at hC hD
      rcases hC with rfl | hC | hC <;> rcases hD with rfl | hD | hD
      · exact Or.inl (fun x hx => hx)
      · exact Or.inr (Or.inl (fun x hx => hO'sub ((IH₁.2.1 D_ hD).2 hx)))
      · exact Or.inr (Or.inl (fun x hx => Finset.sdiff_subset ((IH₂.2.1 D_ hD).2 hx)))
      · exact Or.inl (fun x hx => hO'sub ((IH₁.2.1 C_ hC).2 hx))
      · exact IH₁.2.2.2 C_ hC D_ hD
      · refine Or.inr (Or.inr ?_)
        rw [Finset.disjoint_left]
        intro x hxC hxD
        exact (Finset.mem_sdiff.mp ((IH₂.2.1 D_ hD).2 hxD)).2 ((IH₁.2.1 C_ hC).2 hxC)
      · exact Or.inl (fun x hx => Finset.sdiff_subset ((IH₂.2.1 C_ hC).2 hx))
      · refine Or.inr (Or.inr ?_)
        rw [Finset.disjoint_left]
        intro x hxC hxD
        exact (Finset.mem_sdiff.mp ((IH₂.2.1 C_ hC).2 hxC)).2 ((IH₁.2.1 D_ hD).2 hxD)
      · exact IH₂.2.2.2 C_ hC D_ hD

/-- If the matrix admits a zero-root perfect phylogeny, the nonempty whole-matrix carriers
of an edited state that lie in `A` are clusters of every greedy run on `A`. -/
private theorem carriers_mem_run {C S : Type} [Fintype C] [DecidableEq C] [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (H₀ : Finset (Finset C)) (σ₀ : Finset C → Fin k → S)
    (hier : IsHierarchy Finset.univ H₀) (valid : ValidStates M s₀ H₀ σ₀)
    (A : Finset C) (H : Finset (Finset C)) (h : GreedyRun M s₀ A H)
    (q : Fin k × S) (hne₀ : q.2 ≠ s₀) (hOne : (carriers M Finset.univ q).Nonempty)
    (hsub : carriers M Finset.univ q ⊆ A) : carriers M Finset.univ q ∈ H := by
  revert hsub
  induction h with
  | star A hne hsame =>
    intro hsub
    have hOA : carriers M Finset.univ q = A := by
      refine subset_antisymm hsub fun y hy => ?_
      obtain ⟨x, hx⟩ := hOne
      have hxy : M x = M y := hsame x (hsub hx) y hy
      have hmx : M x q.1 = q.2 := (mem_carriers.mp hx).2
      have hmy : M y q.1 = q.2 := (congrFun hxy q.1).symm.trans hmx
      exact mem_carriers.mpr ⟨Finset.mem_univ y, hmy⟩
    rw [hOA]
    exact Finset.mem_insert.mpr (Or.inl rfl)
  | split A q' H₁ H₂ hq hmax h₁ h₂ IH₁ IH₂ =>
    intro hsub
    have hOne' : (carriers M Finset.univ q').Nonempty := by
      obtain ⟨x, hx⟩ := hq.2.1
      exact ⟨x, carriers_subset_univ M A q' hx⟩
    rcases phy_laminar M s₀ H₀ σ₀ hier valid q q' hne₀ hOne hq.1 hOne' with hOO | hOO | hdis
    · have hOOstar : carriers M Finset.univ q ⊆ carriers M A q' := by
        intro x hx
        have hxA : x ∈ A := hsub hx
        have hxO : x ∈ carriers M Finset.univ q' := hOO hx
        rw [mem_carriers] at hxO ⊢
        exact ⟨hxA, hxO.2⟩
      have hmem := IH₁ hOOstar
      exact Finset.mem_insert_of_mem (Finset.mem_union_left H₂ hmem)
    · by_cases hOA : carriers M Finset.univ q = A
      · rw [hOA]
        exact Finset.mem_insert.mpr (Or.inl rfl)
      · have hO'star : carriers M A q' ⊆ carriers M Finset.univ q := fun x hx =>
          hOO (carriers_subset_univ M A q' hx)
        have heq : carriers M A q = carriers M Finset.univ q :=
          carriers_eq_of_subset M A q hsub
        have helig : IsEligible M s₀ A q := by
          refine ⟨hne₀, ?_, ?_⟩
          · rw [heq]
            exact hOne
          · rw [heq]
            exact hOA
        have hle : (carriers M A q).card ≤ (carriers M A q').card := hmax q helig
        rw [heq] at hle
        have hO'O : carriers M A q' = carriers M Finset.univ q :=
          Finset.eq_of_subset_of_card_le hO'star hle
        have htop : carriers M A q' ∈ H₁ := (run_hierarchy M s₀ _ _ h₁).1
        rw [hO'O] at htop
        exact Finset.mem_insert_of_mem (Finset.mem_union_left H₂ htop)
    · have hsub2 : carriers M Finset.univ q ⊆ A \ carriers M A q' := by
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨hsub hx, ?_⟩
        intro hxO'
        have hxU : x ∈ carriers M Finset.univ q' := carriers_subset_univ M A q' hxO'
        exact (Finset.disjoint_left.mp hdis hx) hxU
      have hmem := IH₂ hsub2
      exact Finset.mem_insert_of_mem (Finset.mem_union_right H₁ hmem)

/-- Carriers over `(q.1, q.2)` are the carriers over `q`. -/
private theorem carriers_eta {C S : Type} [DecidableEq S] [Fintype C] {k : ℕ}
    (M : C → Fin k → S) (q : Fin k × S) :
    carriers M Finset.univ (q.1, q.2) = carriers M Finset.univ q := by
  rw [Prod.mk.eta]

/-- Edited states persist to subclusters. -/
private theorem sigma_persist {C S : Type} [DecidableEq S] [Fintype C] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (P D : Finset C) (i : Fin k)
    (hDne : D.Nonempty) (hDP : D ⊆ P) (hne : sigma M s₀ P i ≠ s₀) :
    sigma M s₀ D i = sigma M s₀ P i := by
  have hcondP : ∃ s : S, s ≠ s₀ ∧ P ⊆ carriers M Finset.univ (i, s) :=
    sigma_cond_of_ne M s₀ P i hne
  have hPeq : sigma M s₀ P i = Classical.choose hcondP := by
    unfold sigma
    exact dite_eq_left hcondP
  have hspec := Classical.choose_spec hcondP
  have hDeq : sigma M s₀ D i = Classical.choose hcondP :=
    sigma_of_subset M s₀ D i (Classical.choose hcondP) hDne
      (fun x hx => hspec.2 (hDP hx)) hspec.1
  rw [hDeq, hPeq]

/-- The root cluster is unedited. -/
private theorem sigma_eq_root {C S : Type} [Fintype C] [DecidableEq S] {k : ℕ}
    (M : C → Fin k → S) (s₀ : S) (H₀ : Finset (Finset C)) (σ₀ : Finset C → Fin k → S)
    (hier : IsHierarchy Finset.univ H₀) (valid : ValidStates M s₀ H₀ σ₀)
    (huniv : (Finset.univ : Finset C).Nonempty) (i : Fin k) :
    sigma M s₀ Finset.univ i = s₀ := by
  have hfalse : ¬∃ s : S, s ≠ s₀ ∧ Finset.univ ⊆ carriers M Finset.univ (i, s) := by
    intro hcon
    obtain ⟨s, hs, hsub⟩ := hcon
    have hneO : (carriers M Finset.univ (i, s)).Nonempty := by
      obtain ⟨x, hx⟩ := huniv
      exact ⟨x, hsub hx⟩
    have hO := phy_carriers_mem M s₀ H₀ σ₀ hier valid (i, s) hs hneO
    exact hO.2.2 (subset_antisymm (carriers_subset M Finset.univ (i, s)) hsub)
  unfold sigma
  exact dite_eq_right hfalse

/-- A transition edge's child is the mutation's carrier set. -/
private theorem edge_child_eq_carriers {C S : Type} [Fintype C] [DecidableEq S]
    {k : ℕ} (M : C → Fin k → S) (s₀ : S) (H : Finset (Finset C))
    (hmem : ∀ D ∈ H, D.Nonempty ∧ D ⊆ Finset.univ)
    (hpairs : ∀ C_ ∈ H, ∀ D_ ∈ H, C_ ⊆ D_ ∨ D_ ⊆ C_ ∨ Disjoint C_ D_)
    (hmemO : ∀ q : Fin k × S, q.2 ≠ s₀ → (carriers M Finset.univ q).Nonempty →
      carriers M Finset.univ q ∈ H)
    (q : Fin k × S) (hq : q.2 ≠ s₀) (P D : Finset C)
    (hedge : IsEdge H P D) (hσP : sigma M s₀ P q.1 = s₀) (hσD : sigma M s₀ D q.1 = q.2) :
    D = carriers M Finset.univ q := by
  obtain ⟨hPH, hDH, hDPss, himm⟩ := hedge
  have hDne : D.Nonempty := (hmem D hDH).1
  have hDO : D ⊆ carriers M Finset.univ q := by
    have hcondD : ∃ s : S, s ≠ s₀ ∧ D ⊆ carriers M Finset.univ (q.1, s) :=
      sigma_cond_of_ne M s₀ D q.1 (by rw [hσD]; exact hq)
    have hsub := sigma_subset M s₀ D q.1 hcondD
    rw [hσD, carriers_eta M q] at hsub
    exact hsub
  have hOneO : (carriers M Finset.univ q).Nonempty := by
    obtain ⟨x, hx⟩ := hDne
    exact ⟨x, hDO hx⟩
  have hOH : carriers M Finset.univ q ∈ H := hmemO q hq hOneO
  by_contra hne
  have hDOss : D ⊂ carriers M Finset.univ q :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hDO, hne⟩
  have hndis : ¬Disjoint P (carriers M Finset.univ q) := by
    intro hdis
    obtain ⟨x, hx⟩ := hDne
    exact (Finset.disjoint_left.mp hdis (hDPss.subset hx) (hDO hx))
  rcases hpairs P hPH _ hOH with hPO | hOP | hdis
  · have hPne : P.Nonempty := (hmem P hPH).1
    have hPO' : P ⊆ carriers M Finset.univ (q.1, q.2) := by
      rw [carriers_eta M q]
      exact hPO
    have hPeq : sigma M s₀ P q.1 = q.2 := sigma_of_subset M s₀ P q.1 q.2 hPne hPO' hq
    exact hq (hPeq.symm.trans hσP)
  · have hPsub : P ⊆ carriers M Finset.univ q := himm _ hOH hDOss
    have hPOeq : P = carriers M Finset.univ q := subset_antisymm hPsub hOP
    have hOeq : sigma M s₀ (carriers M Finset.univ q) q.1 = q.2 := by
      have hOO' : carriers M Finset.univ q ⊆ carriers M Finset.univ (q.1, q.2) := by
        rw [carriers_eta M q]
      exact sigma_of_subset M s₀ _ q.1 q.2 hOneO hOO' hq
    have hPeq : sigma M s₀ P q.1 = q.2 := by
      rw [hPOeq]
      exact hOeq
    exact hq (hPeq.symm.trans hσP)
  · exact absurd hdis hndis

/-- If the matrix admits a zero-root perfect phylogeny and the cell universe is nonempty,
every complete greedy run on all cells admits valid states with MRCA placement. -/
private theorem run_valid_placement {C S : Type} [Fintype C] [DecidableEq C] [DecidableEq S]
    {k : ℕ} (M : C → Fin k → S) (s₀ : S) (H₀ : Finset (Finset C)) (σ₀ : Finset C → Fin k → S)
    (hier : IsHierarchy Finset.univ H₀) (valid : ValidStates M s₀ H₀ σ₀)
    (huniv : (Finset.univ : Finset C).Nonempty)
    (H : Finset (Finset C)) (hrun : GreedyRun M s₀ Finset.univ H) :
    ∃ σ, ValidStates M s₀ H σ ∧ MrcaPlacement M s₀ H σ := by
  have hr := run_hierarchy M s₀ Finset.univ H hrun
  have hmem : ∀ D ∈ H, D.Nonempty ∧ D ⊆ Finset.univ := hr.2.1
  have hpairs : ∀ C_ ∈ H, ∀ D_ ∈ H, C_ ⊆ D_ ∨ D_ ⊆ C_ ∨ Disjoint C_ D_ := hr.2.2.2
  have hmemO : ∀ q : Fin k × S, q.2 ≠ s₀ → (carriers M Finset.univ q).Nonempty →
      carriers M Finset.univ q ∈ H := fun q hne hOne =>
    carriers_mem_run M s₀ H₀ σ₀ hier valid Finset.univ H hrun q hne hOne
      (Finset.subset_univ _)
  refine ⟨sigma M s₀, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact sigma_eq_root M s₀ H₀ σ₀ hier valid huniv i
  · intro c i
    exact sigma_leaf M s₀ c i
  · intro P hP D hD hDP i hne
    exact sigma_persist M s₀ P D i (hmem D hD).1 hDP hne
  · intro q hq P D P' D' hedge hσP hσD hedge' hσP' hσD'
    have hDOeq : D = carriers M Finset.univ q :=
      edge_child_eq_carriers M s₀ H hmem hpairs hmemO q hq P D hedge hσP hσD
    have hD'Oeq : D' = carriers M Finset.univ q :=
      edge_child_eq_carriers M s₀ H hmem hpairs hmemO q hq P' D' hedge' hσP' hσD'
    obtain ⟨hPH, hDH, hDPss, himm⟩ := hedge
    obtain ⟨hP'H, hD'H, hD'P'ss, himm'⟩ := hedge'
    have hPP' : P ⊆ P' := himm P' hP'H (by rw [hDOeq, ← hD'Oeq]; exact hD'P'ss)
    have hP'P : P' ⊆ P := himm' P hPH (by rw [hD'Oeq, ← hDOeq]; exact hDPss)
    exact ⟨subset_antisymm hPP' hP'P, hDOeq.trans hD'Oeq.symm⟩
  · intro q hq hOne
    have hOH : carriers M Finset.univ q ∈ H := hmemO q hq hOne
    have hOune : carriers M Finset.univ q ≠ Finset.univ :=
      (phy_carriers_mem M s₀ H₀ σ₀ hier valid q hq hOne).2.2
    have hOss : carriers M Finset.univ q ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hOune⟩
    have hierH : IsHierarchy Finset.univ H := hr
    obtain ⟨P, hPed⟩ := parent_exists H hierH _ hOH hOss
    obtain ⟨hPH, hOH', hOPss, himm⟩ := hPed
    refine ⟨P, carriers M Finset.univ q, ⟨hPH, hOH', hOPss, himm⟩, ⟨hOne, hOH, fun x hx => hx, ?_⟩,
      ?_, ?_⟩
    · intro E _ hsub
      exact hsub
    · have hfalse : ¬∃ s : S, s ≠ s₀ ∧ P ⊆ carriers M Finset.univ (q.1, s) := by
        intro hcon
        obtain ⟨s, hs, hsub⟩ := hcon
        have hOPsub : carriers M Finset.univ q ⊆ carriers M Finset.univ (q.1, s) :=
          fun x hx => hsub (hOPss.subset hx)
        have hss : q.2 = s := carriers_state_unique M q (q.1, s) rfl hOne hOPsub
        have hOO'' : carriers M Finset.univ q = carriers M Finset.univ (q.1, s) := by
          rw [← hss, Prod.mk.eta]
        rw [← hOO''] at hsub
        have hPO : P = carriers M Finset.univ q :=
          subset_antisymm hsub (hOPss.subset)
        exact (Finset.ssubset_iff_subset_ne.mp hOPss).2 hPO.symm
      unfold sigma
      exact dite_eq_right hfalse
    · have hOO' : carriers M Finset.univ q ⊆ carriers M Finset.univ (q.1, q.2) := by
        rw [carriers_eta M q]
      exact sigma_of_subset M s₀ _ q.1 q.2 hOne hOO' hq

/-- If a finite, nonempty set of cells with a complete multistate character matrix admits a
zero-root perfect phylogeny, greedy most-frequent-mutation splitting completes, and every
completed run is a zero-root perfect phylogeny when observed mutations are placed immediately
above the MRCA of their carriers. In particular, every observed mutation of
maximum whole-matrix frequency labels an edge out of the root of some perfect phylogeny.

The hierarchy representation retains nonbinary stars and distinct cells with identical rows.
The root has no stem edge; consequently a universally carried edited state is excluded by
the hypothesis that a zero-root perfect phylogeny exists. Unobserved states need no placement.

Source: M. G. Jones et al., "Inference of single-cell phylogenies from lineage tracing data
using Cassiopeia", Genome Biology 21 (2020), 92, Methods, Definition 1, Lemma 1 and Theorem 1,
https://doi.org/10.1186/s13059-020-02000-8. -/
public theorem greedy_isZeroRootPerfectPhylogeny {C S : Type}
    [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq S] (k : ℕ)
    (M : C → Fin k → S) (s₀ : S)
    (hphy : ∃ H, IsZeroRootPerfectPhylogeny M s₀ H) :
    (∃ H, GreedyRun M s₀ Finset.univ H) ∧
      (∀ H, GreedyRun M s₀ Finset.univ H →
        IsHierarchy Finset.univ H ∧
          ∃ σ, ValidStates M s₀ H σ ∧ MrcaPlacement M s₀ H σ) ∧
      ∀ (q : Fin k × S), q.2 ≠ s₀ → (carriers M Finset.univ q).Nonempty →
        (∀ (q' : Fin k × S), q'.2 ≠ s₀ →
          (carriers M Finset.univ q').card ≤ (carriers M Finset.univ q).card) →
        ∃ H σ D, IsHierarchy Finset.univ H ∧ ValidStates M s₀ H σ ∧
          IsEdge H Finset.univ D ∧ IsMrca H (carriers M Finset.univ q) D ∧
            σ Finset.univ q.1 = s₀ ∧ σ D q.1 = q.2
    := by
  obtain ⟨H₀, σ₀, hier, valid⟩ := phy_unpack M s₀ hphy
  have huniv : (Finset.univ : Finset C).Nonempty := Finset.univ_nonempty
  have hpart2 : ∀ H, GreedyRun M s₀ Finset.univ H →
      IsHierarchy Finset.univ H ∧
        ∃ σ, ValidStates M s₀ H σ ∧ MrcaPlacement M s₀ H σ := by
    intro H hrun
    have hr := run_hierarchy M s₀ Finset.univ H hrun
    have hvp := run_valid_placement M s₀ H₀ σ₀ hier valid huniv H hrun
    exact ⟨hr, hvp⟩
  refine ⟨?_, hpart2, ?_⟩
  · exact greedy_complete M s₀ Finset.univ huniv
  · intro q hq hOne hmax
    have hOune : carriers M Finset.univ q ≠ Finset.univ :=
      (phy_carriers_mem M s₀ H₀ σ₀ hier valid q hq hOne).2.2
    have helig : IsEligible M s₀ Finset.univ q := ⟨hq, hOne, hOune⟩
    have hmaxelig : ∀ q', IsEligible M s₀ Finset.univ q' →
        (carriers M Finset.univ q').card ≤ (carriers M Finset.univ q).card :=
      fun q' hq' => hmax q' hq'.1
    have hOss : carriers M Finset.univ q ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hOune⟩
    obtain ⟨H₁, h₁⟩ := greedy_complete M s₀ (carriers M Finset.univ q) hOne
    have hne2 : (Finset.univ \ carriers M Finset.univ q).Nonempty := by
      obtain ⟨x, hxU, hxO⟩ := Finset.exists_of_ssubset hOss
      exact ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxO⟩⟩
    obtain ⟨H₂, h₂⟩ := greedy_complete M s₀ (Finset.univ \ carriers M Finset.univ q) hne2
    have hrun' : GreedyRun M s₀ Finset.univ (insert Finset.univ (H₁ ∪ H₂)) :=
      GreedyRun.split Finset.univ q H₁ H₂ helig hmaxelig h₁ h₂
    obtain ⟨hrhier, σ, hvalid, hplace⟩ := hpart2 _ hrun'
    obtain ⟨P, D, hedge, hmrca, hσP, hσD⟩ := hplace q hq hOne
    have hmrca0 := hmrca
    have hedge0 := hedge
    obtain ⟨_, _, hOD, _⟩ := hmrca
    obtain ⟨hPH', _, hDPss, _⟩ := hedge
    have hOPsub : carriers M Finset.univ q ⊆ P :=
      fun x hx => hDPss.subset (hOD hx)
    have hOPne : carriers M Finset.univ q ≠ P := by
      intro heq
      have hDOss : D ⊂ carriers M Finset.univ q := by
        rw [heq]
        exact hDPss
      have hDOeq : D = carriers M Finset.univ q :=
        subset_antisymm (hDOss.subset) hOD
      exact (Finset.ssubset_iff_subset_ne.mp hDOss).2 hDOeq
    have hOPss : carriers M Finset.univ q ⊂ P :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hOPsub, hOPne⟩
    have hPeq : P = Finset.univ := by
      rw [Finset.mem_insert, Finset.mem_union] at hPH'
      rcases hPH' with rfl | hPH' | hPH'
      · rfl
      · have hsub : P ⊆ carriers M Finset.univ q :=
          ((run_hierarchy M s₀ _ _ h₁).2.1 P hPH').2
        have hPO : P = carriers M Finset.univ q := subset_antisymm hsub hOPsub
        exact absurd hPO.symm (Finset.ssubset_iff_subset_ne.mp hOPss).2
      · have hsub : P ⊆ Finset.univ \ carriers M Finset.univ q :=
          ((run_hierarchy M s₀ _ _ h₂).2.1 P hPH').2
        obtain ⟨x, hx⟩ := hOne
        have hxAO : x ∈ Finset.univ \ carriers M Finset.univ q := hsub (hOPsub hx)
        exact absurd hx (Finset.mem_sdiff.mp hxAO).2
    have hedgeU : IsEdge (insert Finset.univ (H₁ ∪ H₂)) Finset.univ D := by
      rw [hPeq] at hedge0
      exact hedge0
    exact ⟨_, σ, D, hrhier, hvalid, hedgeU, hmrca0, hvalid.1 q.1, hσD⟩

end WantedExt.Biology.GreedyPerfectPhylogenyWanted
