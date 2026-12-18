/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Antichain
public import MathlibExt.InformationTheory.ConditionalEntropy
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Double-redundancy lattice and the fifteen-for-free property

The four PID antichains and their product index the integrated information decomposition.
For a two-component process, the sixteen double-redundancy atoms are the Möbius inversion,
on the product of the Williams–Beer lattices, of a double-redundancy function satisfying
the compatibility and subset-equality axioms. Fixing a single-target redundancy function
and the bottom-to-bottom atom determines the remaining fifteen atoms, which sum to the
time-delayed mutual information.

The proof builds a double-redundancy function by minimal-element normalization of the
input redundancy, inverts it to atoms by strong induction over the lattice levels, and
shows the atoms sum to the time-delayed mutual information by invariance of mutual
information under reindexing of the two components.

## Main results

* `WantedExt.Biology.DoubleRedundancyWanted.ComponentSet`: the component subsets.
* `WantedExt.Biology.DoubleRedundancyWanted.SourceFamily`: finite families of component
  subsets.
* `WantedExt.Biology.DoubleRedundancyWanted.PIDNode`: the four-node diamond.
* `WantedExt.Biology.DoubleRedundancyWanted.antichain`: the canonical antichains.
* `WantedExt.Biology.DoubleRedundancyWanted.IsSourceFamily`: nonempty families of
  nonempty sets.
* `WantedExt.Biology.DoubleRedundancyWanted.DoubleNode`: source and target antichains.
* `WantedExt.Biology.DoubleRedundancyWanted.subsystemInformation`: the mutual information
  between past and future subvectors.
* `WantedExt.Biology.DoubleRedundancyWanted.IsSingleTargetRedundancy`: self-redundancy
  and subset equality for single-target redundancy.
* `WantedExt.Biology.DoubleRedundancyWanted.IsDoubleRedundancy`: the compatibility and
  subset-equality axioms.
* `WantedExt.Biology.DoubleRedundancyWanted.IsAtomDecomposition`: the Möbius inversion
  relating double redundancy and atoms.
* `WantedExt.Biology.DoubleRedundancyWanted.existsUnique_fifteenForFree`: fifteen for
  free.

## References

* P. A. M. Mediano et al., “Toward a unified taxonomy of information dynamics via
  Integrated Information Decomposition”, PNAS 122(39) (2025), e2423297122,
  Eqs. (5)–(11), Axioms 1–2, Definition 1 and Proposition 1,
  https://doi.org/10.1073/pnas.2423297122.
-/

@[expose] public section

namespace WantedExt.Biology.DoubleRedundancyWanted

open Finset MeasureTheory

/-- Component subsets; $0$ and $1$ label the two components. -/
abbrev ComponentSet := Finset (Fin 2)

/-- Finite families of component subsets, including non-antichains. -/
abbrev SourceFamily := Finset ComponentSet

/-- The four-node diamond, encoded by subsets of the two component labels. -/
abbrev PIDNode := ComponentSet

/-- Canonical antichains: $\emptyset$ represents $\{\{0\}, \{1\}\}$; each nonempty $s$ represents
$\{s\}$. -/
def antichain (s : PIDNode) : SourceFamily :=
  if s = ∅ then {{0}, {1}} else {s}

/-- Nonempty families whose members are nonempty. -/
def IsSourceFamily (α : SourceFamily) : Prop :=
  α.Nonempty ∧ ∀ a ∈ α, a.Nonempty

/-- Source and target antichains, with the componentwise product lattice order. -/
abbrev DoubleNode := PIDNode × PIDNode

/-- Mutual information in bits between the indicated past and future subvectors of a joint
probability measure on arbitrary measurable state spaces, converted to a real number. -/
noncomputable def subsystemInformation {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T))) (a b : ComponentSet) : ℝ :=
  (InformationTheory.measureMutualInformation
    (p.map fun z ↦ ((fun i : a ↦ z.1 i), (fun j : b ↦ z.2 j)))).toReal

/-- A single-target redundancy $\mathrm{Red}(d, \alpha, t)$ ($d = \mathrm{false}$: past sources,
future target; $d = \mathrm{true}$: future sources, past target) satisfies two conditions.
Self-redundancy: for nonempty $a$ and $b$, $\mathrm{Red}(\mathrm{false}, \{a\}, b)$ and
$\mathrm{Red}(\mathrm{true}, \{b\}, a)$ both equal the real mutual information, in bits, between the
past subvector on $a$ and the future subvector on $b$. Subset equality: for either $d$, a nonempty
family $\alpha$ of nonempty sets, a nonempty target $t$, $a \in \alpha$ and $a \subseteq b$, adding
$b$ to $\alpha$ leaves $\mathrm{Red}(d, \alpha, t)$ unchanged. The joint law is on arbitrary
measurable state spaces; finite total mutual information is assumed in the fifteen-for-free
statement. -/
def IsSingleTargetRedundancy {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T)))
    (Red : Bool → SourceFamily → ComponentSet → ℝ) : Prop :=
  (∀ a b : ComponentSet, a.Nonempty → b.Nonempty →
    Red false {a} b = subsystemInformation p a b ∧
      Red true {b} a = subsystemInformation p a b) ∧
  (∀ (d : Bool) (α : SourceFamily) (t a b : ComponentSet),
    IsSourceFamily α → t.Nonempty → a ∈ α → a ⊆ b →
      Red d (insert b α) t = Red d α t)

/-- For nonempty families $\alpha$ (past sources) and $\beta$ (future targets) of nonempty sets:
Axiom 1 (compatibility) requires that if $\beta = \{b\}$ then
$\mathrm{cap}(\alpha, \beta) = \mathrm{Red}(\mathrm{false}, \alpha, b)$; if $\alpha = \{a\}$ then
$\mathrm{cap}(\alpha, \beta) = \mathrm{Red}(\mathrm{true}, \beta, a)$; and if $\alpha = \{a\}$ and
$\beta = \{b\}$ then $\mathrm{cap}(\alpha, \beta)$ is the real mutual information, in bits, between
the past subvector on $a$ and the future subvector on $b$. The law is on arbitrary measurable state
spaces. Axiom 2 (subset equality) requires that adding to $\alpha$, or to $\beta$, a superset of one
of its members leaves $\mathrm{cap}(\alpha, \beta)$ unchanged. Axiom 1 is stated in Mediano et al.
for antichains; it is imposed here on all nonempty families.

Source: P. A. M. Mediano et al., PNAS 122(39) (2025), e2423297122, Axioms 1–2,
https://doi.org/10.1073/pnas.2423297122. -/
def IsDoubleRedundancy {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T)))
    (Red : Bool → SourceFamily → ComponentSet → ℝ)
    (cap : SourceFamily → SourceFamily → ℝ) : Prop :=
  (∀ α β : SourceFamily, IsSourceFamily α → IsSourceFamily β →
    (∀ b : ComponentSet, β = {b} → cap α β = Red false α b) ∧
    (∀ a : ComponentSet, α = {a} → cap α β = Red true β a) ∧
    (∀ a b : ComponentSet, α = {a} → β = {b} →
      cap α β = subsystemInformation p a b)) ∧
  (∀ (α β : SourceFamily) (a b : ComponentSet),
    IsSourceFamily α → IsSourceFamily β → a ∈ α → a ⊆ b →
      cap (insert b α) β = cap α β) ∧
  (∀ (α β : SourceFamily) (a b : ComponentSet),
    IsSourceFamily α → IsSourceFamily β → a ∈ β → a ⊆ b →
      cap α (insert b β) = cap α β)

/-- For every node $n$ of the product lattice, $\mathrm{cap}$ of its source and target antichains
equals the sum of $\mathrm{atom}(m)$ over all nodes $m \le n$, and $\mathrm{atom}(n)$ equals that
value minus the sum of $\mathrm{atom}(m)$ over all $m < n$. The order is the product of the
Williams–Beer orders. -/
def IsAtomDecomposition (cap : SourceFamily → SourceFamily → ℝ)
    (atom : DoubleNode → ℝ) : Prop := by
  classical
  exact ∀ n : DoubleNode,
    cap (antichain n.1) (antichain n.2) = (∑ m with m ≤ n, atom m) ∧
    atom n = cap (antichain n.1) (antichain n.2) - ∑ m with m < n, atom m

private noncomputable def minElems (α : SourceFamily) : SourceFamily :=
  α.filter (fun a ↦ ∀ c ∈ α, c ⊆ a → c = a)

private theorem mem_minElems {α : SourceFamily} {a : ComponentSet} :
    a ∈ minElems α ↔ a ∈ α ∧ ∀ c ∈ α, c ⊆ a → c = a := by
  simp [minElems]

private theorem minElems_subset (α : SourceFamily) : minElems α ⊆ α :=
  Finset.filter_subset _ _

private theorem minElems_singleton (b : ComponentSet) : minElems {b} = {b} := by
  ext x
  simp only [mem_minElems, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, -⟩
    exact hx
  · intro hx
    exact ⟨hx, fun c hc _ ↦ hc.trans hx.symm⟩

private theorem minElems_insert {α : SourceFamily} {a b : ComponentSet}
    (ha : a ∈ α) (hab : a ⊆ b) : minElems (insert b α) = minElems α := by
  by_cases hb : b ∈ α
  · rw [Finset.insert_eq_of_mem hb]
  · ext x
    simp only [mem_minElems]
    by_cases hxb : x = b
    · subst x
      have hfalse : ¬ (∀ c ∈ insert b α, c ⊆ b → c = b) := by
        intro h
        exact hb ((h a (Finset.mem_insert_of_mem ha) hab) ▸ ha)
      have hL : (b ∈ insert b α ∧ ∀ c ∈ insert b α, c ⊆ b → c = b) ↔ False :=
        iff_of_false (fun h ↦ hfalse h.2) not_false
      have hR : (b ∈ α ∧ ∀ c ∈ α, c ⊆ b → c = b) ↔ False :=
        iff_of_false (fun h ↦ hb h.1) not_false
      exact hL.trans hR.symm
    · have hmem : x ∈ insert b α ↔ x ∈ α := by
        simp [Finset.mem_insert, hxb]
      rw [hmem]
      constructor
      · intro h
        exact ⟨h.1, fun c hc hsub ↦ h.2 c (Finset.mem_insert_of_mem hc) hsub⟩
      · intro h
        refine ⟨h.1, fun d hd hsub ↦ ?_⟩
        rcases Finset.mem_insert.mp hd with rfl | hdα
        · have hax : a = x := h.2 a ha (le_trans hab hsub)
          exact le_antisymm hsub (hax ▸ hab)
        · exact h.2 d hdα hsub

private theorem minElems_erase_of_not_minimal {α : SourceFamily} {b c : ComponentSet}
    (hc : c ∈ α) (hcb : c ⊆ b) (hcn : c ≠ b) :
    minElems (α.erase b) = minElems α := by
  ext x
  simp only [mem_minElems]
  by_cases hxb : x = b
  · subst x
    have hfalse : ¬ (∀ d ∈ α, d ⊆ b → d = b) := fun h ↦ hcn (h c hc hcb)
    have hL : (b ∈ α.erase b ∧ ∀ d ∈ α.erase b, d ⊆ b → d = b) ↔ False :=
      iff_of_false (fun h ↦ (Finset.mem_erase.mp h.1).1 rfl) not_false
    have hR : (b ∈ α ∧ ∀ d ∈ α, d ⊆ b → d = b) ↔ False :=
      iff_of_false (fun h ↦ hfalse h.2) not_false
    exact hL.trans hR.symm
  · have hmem : x ∈ α.erase b ↔ x ∈ α := by
      simp [Finset.mem_erase, hxb]
    rw [hmem]
    constructor
    · intro h
      refine ⟨h.1, fun d hdα hdsub ↦ ?_⟩
      by_cases hdb : d = b
      · subst d
        have hcmem : c ∈ α.erase b := by simp [Finset.mem_erase, hc, hcn]
        have hcx : c = x := h.2 c hcmem (le_trans hcb hdsub)
        exact le_antisymm hdsub (hcx ▸ hcb)
      · exact h.2 d (Finset.mem_erase.mpr ⟨hdb, hdα⟩) hdsub
    · intro h
      exact ⟨h.1, fun d hd hsub ↦ h.2 d (Finset.mem_of_mem_erase hd) hsub⟩

private theorem antichain_isSourceFamily (s : PIDNode) : IsSourceFamily (antichain s) := by
  unfold antichain
  by_cases hs : s = ∅
  · rw [ite_eq_left hs]
    refine ⟨⟨{0}, Finset.mem_insert_self {0} {{1}}⟩, fun a ha ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨0, Finset.mem_singleton_self 0⟩
    · exact ⟨1, Finset.mem_singleton_self 1⟩
  · rw [ite_eq_right hs]
    refine ⟨⟨s, Finset.mem_singleton_self s⟩, fun a ha ↦ ?_⟩
    rw [Finset.mem_singleton.mp ha]
    exact Finset.nonempty_iff_ne_empty.mpr hs

private theorem antichain_mem_singleton {s : PIDNode} (hs : s ≠ ∅) :
    antichain s = {s} := by
  unfold antichain
  rw [ite_eq_right hs]

private theorem isSourceFamily_singleton {a : ComponentSet} (ha : a.Nonempty) :
    IsSourceFamily {a} :=
  ⟨⟨a, Finset.mem_singleton_self a⟩, fun x hx ↦ by rwa [Finset.mem_singleton.mp hx]⟩

private theorem Red_eq_Red_minElems {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T))}
    {Red : Bool → SourceFamily → ComponentSet → ℝ}
    (hRed : IsSingleTargetRedundancy p Red)
    {d : Bool} {α : SourceFamily} {t : ComponentSet}
    (hα : IsSourceFamily α) (ht : t.Nonempty) :
    Red d α t = Red d (minElems α) t := by
  suffices h : ∀ (k : ℕ) (α : SourceFamily), α.card ≤ k → IsSourceFamily α →
      Red d α t = Red d (minElems α) t from h α.card α le_rfl hα
  intro k
  induction k with
  | zero =>
      intro α hcard hα
      have hempty : α = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      exact False.elim (Finset.nonempty_iff_ne_empty.mp (hempty ▸ hα.1) rfl)
  | succ k ih =>
      intro α hcard hα
      by_cases hall : ∀ a ∈ α, ∀ c ∈ α, c ⊆ a → c = a
      · have hmin : minElems α = α := by
          ext x
          simp only [mem_minElems]
          constructor
          · rintro ⟨hx, -⟩
            exact hx
          · intro hx
            exact ⟨hx, fun c hc hsub ↦ hall x hx c hc hsub⟩
        rw [hmin]
      · push Not at hall
        obtain ⟨b, hb, c, hc, hcb, hcn⟩ := hall
        have hαeq : α = insert b (α.erase b) := (Finset.insert_erase hb).symm
        have hcmem : c ∈ α.erase b := by simp [Finset.mem_erase, hc, hcn]
        have hαerase : IsSourceFamily (α.erase b) := by
          refine ⟨⟨c, hcmem⟩, fun a ha ↦ ?_⟩
          exact hα.2 a (Finset.mem_of_mem_erase ha)
        have hcard' : (α.erase b).card ≤ k := by
          have h := Finset.card_erase_of_mem hb
          omega
        have hstep : Red d α t = Red d (α.erase b) t := by
          conv_lhs => rw [hαeq]
          exact hRed.2 d (α.erase b) t c b hαerase ht hcmem hcb
        rw [hstep, ih _ hcard' hαerase, minElems_erase_of_not_minimal hc hcb hcn]

private noncomputable def baseCap (Red : Bool → SourceFamily → ComponentSet → ℝ)
    (bottomAtom : ℝ) (α' β' : SourceFamily) : ℝ :=
  if hβ : ∃ b, β' = {b} then Red false α' hβ.choose
  else if hα : ∃ a, α' = {a} then Red true β' hα.choose
  else if (α', β') = (antichain ∅, antichain ∅) then bottomAtom else 0

private theorem choose_singleton {β' : SourceFamily} {b : ComponentSet}
    (hβ : ∃ b, β' = {b}) (hb : β' = {b}) : hβ.choose = b := by
  have h2 : ({hβ.choose} : SourceFamily) = {b} := by
    rw [← hβ.choose_spec, hb]
  exact Finset.singleton_inj.mp h2

private theorem baseCap_of_right_singleton
    {Red : Bool → SourceFamily → ComponentSet → ℝ} {bottomAtom : ℝ}
    {α' : SourceFamily} {b : ComponentSet} :
    baseCap Red bottomAtom α' {b} = Red false α' b := by
  unfold baseCap
  rw [dite_eq_left ⟨b, rfl⟩, choose_singleton _ rfl]

private theorem baseCap_of_left_singleton_of_not_right
    {Red : Bool → SourceFamily → ComponentSet → ℝ} {bottomAtom : ℝ}
    {a : ComponentSet} {β' : SourceFamily} (hβ : ¬ ∃ b, β' = {b}) :
    baseCap Red bottomAtom {a} β' = Red true β' a := by
  unfold baseCap
  rw [dite_eq_right hβ, dite_eq_left ⟨a, rfl⟩, choose_singleton _ rfl]

private theorem baseCap_bottom (Red : Bool → SourceFamily → ComponentSet → ℝ)
    (bottomAtom : ℝ) :
    baseCap Red bottomAtom (antichain ∅) (antichain ∅) = bottomAtom := by
  have hanti : antichain ∅ = ({{0}, {1}} : SourceFamily) := by
    unfold antichain
    rw [ite_eq_left rfl]
  have hnosingle : ¬ ∃ b, ({{0}, {1}} : SourceFamily) = {b} := by decide
  unfold baseCap
  rw [hanti, dite_eq_right hnosingle, dite_eq_right hnosingle]
  simp

private theorem minElems_bottom : minElems (antichain ∅) = antichain ∅ := by
  have hanti : antichain ∅ = ({{0}, {1}} : SourceFamily) := by
    unfold antichain
    rw [ite_eq_left rfl]
  rw [hanti]
  ext x
  simp only [mem_minElems, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, -⟩
    exact hx
  · intro hx
    refine ⟨hx, fun c hc hsub ↦ ?_⟩
    rcases hx with rfl | rfl <;> rcases hc with rfl | rfl
    · rfl
    · exact absurd hsub (by decide)
    · exact absurd hsub (by decide)
    · rfl

private noncomputable def capZero (Red : Bool → SourceFamily → ComponentSet → ℝ)
    (bottomAtom : ℝ) (α β : SourceFamily) : ℝ :=
  baseCap Red bottomAtom (minElems α) (minElems β)

private theorem capZero_subset_left {Red : Bool → SourceFamily → ComponentSet → ℝ}
    {bottomAtom : ℝ} {α β : SourceFamily} {a b : ComponentSet}
    (ha : a ∈ α) (hab : a ⊆ b) :
    capZero Red bottomAtom (insert b α) β = capZero Red bottomAtom α β := by
  unfold capZero
  rw [minElems_insert ha hab]

private theorem capZero_subset_right {Red : Bool → SourceFamily → ComponentSet → ℝ}
    {bottomAtom : ℝ} {α β : SourceFamily} {a b : ComponentSet}
    (ha : a ∈ β) (hab : a ⊆ b) :
    capZero Red bottomAtom α (insert b β) = capZero Red bottomAtom α β := by
  unfold capZero
  rw [minElems_insert ha hab]

private theorem capZero_singleton_right {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] {p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T))}
    {Red : Bool → SourceFamily → ComponentSet → ℝ} {bottomAtom : ℝ}
    (hRed : IsSingleTargetRedundancy p Red)
    {α : SourceFamily} {b : ComponentSet}
    (hα : IsSourceFamily α) (hb : b.Nonempty) :
    capZero Red bottomAtom α {b} = Red false α b := by
  unfold capZero
  rw [minElems_singleton, baseCap_of_right_singleton]
  exact (Red_eq_Red_minElems hRed hα hb).symm

private theorem capZero_singleton_left {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] {p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T))}
    {Red : Bool → SourceFamily → ComponentSet → ℝ} {bottomAtom : ℝ}
    (hRed : IsSingleTargetRedundancy p Red)
    {a : ComponentSet} {β : SourceFamily}
    (ha : a.Nonempty) (hβ : IsSourceFamily β) :
    capZero Red bottomAtom {a} β = Red true β a := by
  unfold capZero
  rw [minElems_singleton]
  by_cases hβ' : ∃ b, minElems β = {b}
  · obtain ⟨b', hb'⟩ := hβ'
    have hbase : baseCap Red bottomAtom {a} (minElems β) = Red false {a} b' := by
      unfold baseCap
      rw [dite_eq_left ⟨b', hb'⟩, choose_singleton _ hb']
    rw [hbase]
    have hb'mem : b' ∈ minElems β := by
      rw [hb']
      exact Finset.mem_singleton_self b'
    have hb'nonempty : b'.Nonempty := hβ.2 b' (minElems_subset β hb'mem)
    have hself := hRed.1 a b' ha hb'nonempty
    have hred : Red true β a = Red true (minElems β) a :=
      Red_eq_Red_minElems hRed hβ ha
    rw [hred, hb', hself.1, hself.2]
  · have hbase : baseCap Red bottomAtom {a} (minElems β) =
        Red true (minElems β) a :=
      baseCap_of_left_singleton_of_not_right hβ'
    rw [hbase]
    exact (Red_eq_Red_minElems hRed hβ ha).symm

private theorem capZero_singleton_both {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] {p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T))}
    {Red : Bool → SourceFamily → ComponentSet → ℝ} {bottomAtom : ℝ}
    (hRed : IsSingleTargetRedundancy p Red)
    {a b : ComponentSet} (ha : a.Nonempty) (hb : b.Nonempty) :
    capZero Red bottomAtom {a} {b} = subsystemInformation p a b := by
  rw [capZero_singleton_right hRed (isSourceFamily_singleton ha) hb]
  exact (hRed.1 a b ha hb).1

private theorem isDoubleRedundancy_capZero {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] (p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T)))
    {Red : Bool → SourceFamily → ComponentSet → ℝ}
    (hRed : IsSingleTargetRedundancy p Red) (bottomAtom : ℝ) :
    IsDoubleRedundancy p Red (capZero Red bottomAtom) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β hα hβ
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      subst hb
      exact capZero_singleton_right hRed hα (hβ.2 b (Finset.mem_singleton_self b))
    · intro a ha
      subst ha
      exact capZero_singleton_left hRed (hα.2 a (Finset.mem_singleton_self a)) hβ
    · intro a b ha hb
      subst ha
      subst hb
      exact capZero_singleton_both hRed (hα.2 a (Finset.mem_singleton_self a))
        (hβ.2 b (Finset.mem_singleton_self b))
  · intro α β a b _ _ ha hab
    exact capZero_subset_left ha hab
  · intro α β a b _ _ ha hab
    exact capZero_subset_right ha hab

private theorem cap_eq_of_right_singleton {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] {p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T))}
    {Red : Bool → SourceFamily → ComponentSet → ℝ}
    {cap : SourceFamily → SourceFamily → ℝ}
    (hcap : IsDoubleRedundancy p Red cap)
    {α : SourceFamily} {b : ComponentSet}
    (hα : IsSourceFamily α) (hb : IsSourceFamily {b}) :
    cap α {b} = Red false α b :=
  (hcap.1 α {b} hα hb).1 b rfl

private theorem cap_eq_of_left_singleton {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] {p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T))}
    {Red : Bool → SourceFamily → ComponentSet → ℝ}
    {cap : SourceFamily → SourceFamily → ℝ}
    (hcap : IsDoubleRedundancy p Red cap)
    {a : ComponentSet} {β : SourceFamily}
    (ha : IsSourceFamily {a}) (hβ : IsSourceFamily β) :
    cap {a} β = Red true β a :=
  (hcap.1 {a} β ha hβ).2.1 a rfl

private theorem cap_eq_of_both_singleton {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] {p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T))}
    {Red : Bool → SourceFamily → ComponentSet → ℝ}
    {cap : SourceFamily → SourceFamily → ℝ}
    (hcap : IsDoubleRedundancy p Red cap)
    {a b : ComponentSet} (ha : IsSourceFamily {a}) (hb : IsSourceFamily {b}) :
    cap {a} {b} = subsystemInformation p a b :=
  (hcap.1 {a} {b} ha hb).2.2 a b rfl rfl

private theorem cap_node_eq_mi {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T))}
    {Red : Bool → SourceFamily → ComponentSet → ℝ}
    {cap : SourceFamily → SourceFamily → ℝ}
    (hcap : IsDoubleRedundancy p Red cap)
    {n : DoubleNode} (h1 : n.1 ≠ ∅) (h2 : n.2 ≠ ∅) :
    cap (antichain n.1) (antichain n.2) = subsystemInformation p n.1 n.2 := by
  rw [antichain_mem_singleton h1, antichain_mem_singleton h2]
  exact cap_eq_of_both_singleton hcap
    (isSourceFamily_singleton (Finset.nonempty_iff_ne_empty.mpr h1))
    (isSourceFamily_singleton (Finset.nonempty_iff_ne_empty.mpr h2))

private theorem cap_node_eq_red_false {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] {p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T))}
    {Red : Bool → SourceFamily → ComponentSet → ℝ}
    {cap : SourceFamily → SourceFamily → ℝ}
    (hcap : IsDoubleRedundancy p Red cap)
    {n : DoubleNode} (h2 : n.2 ≠ ∅) :
    cap (antichain n.1) (antichain n.2) = Red false (antichain n.1) n.2 := by
  rw [antichain_mem_singleton h2]
  exact cap_eq_of_right_singleton hcap (antichain_isSourceFamily n.1)
    (isSourceFamily_singleton (Finset.nonempty_iff_ne_empty.mpr h2))

private theorem cap_node_eq_red_true {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] {p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T))}
    {Red : Bool → SourceFamily → ComponentSet → ℝ}
    {cap : SourceFamily → SourceFamily → ℝ}
    (hcap : IsDoubleRedundancy p Red cap)
    {n : DoubleNode} (h1 : n.1 ≠ ∅) :
    cap (antichain n.1) (antichain n.2) = Red true (antichain n.2) n.1 := by
  rw [antichain_mem_singleton h1]
  exact cap_eq_of_left_singleton hcap
    (isSourceFamily_singleton (Finset.nonempty_iff_ne_empty.mpr h1))
    (antichain_isSourceFamily n.2)

private theorem botNode_le (m : DoubleNode) : (∅, ∅) ≤ m := by
  rw [Prod.le_def]
  exact ⟨Finset.empty_subset _, Finset.empty_subset _⟩

private theorem not_lt_botNode (m : DoubleNode) : ¬ m < (∅, ∅) :=
  fun h ↦ not_le_of_gt h (botNode_le m)

open scoped Classical in
private theorem sum_lt_botNode {f : DoubleNode → ℝ} :
    (∑ m with m < (∅, ∅), f m) = 0 := by
  rw [Finset.filter_false_of_mem (fun m _ ↦ not_lt_botNode m), Finset.sum_empty]

private theorem capZero_bottom (Red : Bool → SourceFamily → ComponentSet → ℝ)
    (bottomAtom : ℝ) :
    capZero Red bottomAtom (antichain ∅) (antichain ∅) = bottomAtom := by
  unfold capZero
  simp only [minElems_bottom]
  exact baseCap_bottom Red bottomAtom

private theorem cap_bottom_eq {cap : SourceFamily → SourceFamily → ℝ}
    {atom : DoubleNode → ℝ} {bottomAtom : ℝ}
    (hdec : IsAtomDecomposition cap atom) (hatom : atom (∅, ∅) = bottomAtom) :
    cap (antichain ∅) (antichain ∅) = bottomAtom := by
  have h := (hdec (∅, ∅)).2
  simp only [sum_lt_botNode, sub_zero] at h
  rw [hatom] at h
  exact h.symm

private theorem cap_eq_capZero_on_nodes {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] {p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T))}
    {Red : Bool → SourceFamily → ComponentSet → ℝ}
    {cap : SourceFamily → SourceFamily → ℝ} {atom : DoubleNode → ℝ} {bottomAtom : ℝ}
    (hRed : IsSingleTargetRedundancy p Red) (hcap : IsDoubleRedundancy p Red cap)
    (hdec : IsAtomDecomposition cap atom) (hatom : atom (∅, ∅) = bottomAtom)
    (n : DoubleNode) :
    cap (antichain n.1) (antichain n.2) =
      capZero Red bottomAtom (antichain n.1) (antichain n.2) := by
  by_cases hn : n = (∅, ∅)
  · subst hn
    exact (cap_bottom_eq hdec hatom).trans (Eq.symm (capZero_bottom Red bottomAtom))
  · by_cases h2 : n.2 = ∅
    · have h1 : n.1 ≠ ∅ := fun h ↦ hn (Prod.ext_iff.mpr ⟨h, h2⟩)
      rw [cap_node_eq_red_true hcap h1,
        cap_node_eq_red_true (isDoubleRedundancy_capZero p hRed bottomAtom) h1]
    · rw [cap_node_eq_red_false hcap h2,
        cap_node_eq_red_false (isDoubleRedundancy_capZero p hRed bottomAtom) h2]

private theorem card_sum_lt_of_lt {m n : DoubleNode} (h : m < n) :
    m.1.card + m.2.card < n.1.card + n.2.card := by
  rw [lt_iff_le_and_ne, Prod.le_def] at h
  obtain ⟨⟨h1, h2⟩, hne⟩ := h
  have h1c : m.1.card ≤ n.1.card := Finset.card_le_card h1
  have h2c : m.2.card ≤ n.2.card := Finset.card_le_card h2
  by_cases heq1 : m.1 = n.1
  · have hne2 : m.2 ≠ n.2 := fun heq2 ↦ hne (Prod.ext_iff.mpr ⟨heq1, heq2⟩)
    have hss : m.2 ⊂ n.2 := Finset.ssubset_iff_subset_ne.mpr ⟨h2, hne2⟩
    have hlt2 := Finset.card_lt_card hss
    have heqc : m.1.card = n.1.card := congrArg Finset.card heq1
    omega
  · have hss : m.1 ⊂ n.1 := Finset.ssubset_iff_subset_ne.mpr ⟨h1, heq1⟩
    have hlt1 := Finset.card_lt_card hss
    omega

open scoped Classical in
private theorem atom_exists_aux (Red : Bool → SourceFamily → ComponentSet → ℝ)
    (bottomAtom : ℝ) (k : ℕ) :
    ∃ f : DoubleNode → ℝ, ∀ n : DoubleNode, n.1.card + n.2.card ≤ k →
      f n = capZero Red bottomAtom (antichain n.1) (antichain n.2) -
        ∑ m with m < n, f m := by
  induction k with
  | zero =>
      refine ⟨fun _ ↦ capZero Red bottomAtom (antichain ∅) (antichain ∅),
        fun n hn ↦ ?_⟩
      have h0 : n.1.card + n.2.card = 0 := Nat.le_zero.mp hn
      have e1 : n.1 = ∅ := Finset.card_eq_zero.mp (by omega)
      have e2 : n.2 = ∅ := Finset.card_eq_zero.mp (by omega)
      have en : n = (∅, ∅) := Prod.ext_iff.mpr ⟨e1, e2⟩
      subst en
      simp only [sum_lt_botNode, sub_zero]
  | succ k ih =>
      obtain ⟨f, hf⟩ := ih
      refine ⟨fun n ↦ if h : n.1.card + n.2.card ≤ k then f n
        else capZero Red bottomAtom (antichain n.1) (antichain n.2) -
          ∑ m with m < n, f m, fun n hn ↦ ?_⟩
      by_cases hk : n.1.card + n.2.card ≤ k
      · simp only [dite_eq_left hk]
        rw [hf n hk]
        congr 1
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mem_filter] at hm
        have hlt := card_sum_lt_of_lt hm.2
        have hmk : m.1.card + m.2.card ≤ k := by omega
        simp only [dite_eq_left hmk]
      · simp only [dite_eq_right hk]
        congr 1
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mem_filter] at hm
        have hlt := card_sum_lt_of_lt hm.2
        have hmk : m.1.card + m.2.card ≤ k := by omega
        simp only [dite_eq_left hmk]

private noncomputable def atomZero (Red : Bool → SourceFamily → ComponentSet → ℝ)
    (bottomAtom : ℝ) : DoubleNode → ℝ :=
  Classical.choose (atom_exists_aux Red bottomAtom 4)

open scoped Classical in
private theorem atomZero_spec (Red : Bool → SourceFamily → ComponentSet → ℝ)
    (bottomAtom : ℝ) (n : DoubleNode) :
    atomZero Red bottomAtom n =
      capZero Red bottomAtom (antichain n.1) (antichain n.2) -
        ∑ m with m < n, atomZero Red bottomAtom m := by
  have hspec := Classical.choose_spec (atom_exists_aux Red bottomAtom 4)
  have hle : n.1.card + n.2.card ≤ 4 := by
    have h1 : n.1.card ≤ 2 := by
      calc n.1.card ≤ Finset.univ.card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 2 := by rw [Finset.card_univ, Fintype.card_fin]
    have h2 : n.2.card ≤ 2 := by
      calc n.2.card ≤ Finset.univ.card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 2 := by rw [Finset.card_univ, Fintype.card_fin]
    omega
  exact hspec n hle

open scoped Classical in
private theorem atomZero_bottom (Red : Bool → SourceFamily → ComponentSet → ℝ)
    (bottomAtom : ℝ) :
    atomZero Red bottomAtom (∅, ∅) = bottomAtom := by
  have h := atomZero_spec Red bottomAtom (∅, ∅)
  rw [sum_lt_botNode, sub_zero] at h
  exact h.trans (capZero_bottom Red bottomAtom)

open scoped Classical in
private theorem sum_le_eq_add_sum_lt (n : DoubleNode) (f : DoubleNode → ℝ) :
    (∑ m with m ≤ n, f m) = f n + ∑ m with m < n, f m := by
  have hsplit : Finset.univ.filter (fun m : DoubleNode ↦ m ≤ n) =
      insert n (Finset.univ.filter (fun m : DoubleNode ↦ m < n)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [lt_iff_le_and_ne]
    constructor
    · intro hle
      by_cases heq : m = n
      · exact Or.inl heq
      · exact Or.inr ⟨hle, heq⟩
    · rintro (rfl | ⟨hle, -⟩)
      · exact le_refl _
      · exact hle
  have hnotin : n ∉ Finset.univ.filter (fun m : DoubleNode ↦ m < n) := by
    simp
  rw [hsplit, Finset.sum_insert hnotin]

open scoped Classical in
private theorem isAtomDecomposition_zero (Red : Bool → SourceFamily → ComponentSet → ℝ)
    (bottomAtom : ℝ) :
    IsAtomDecomposition (capZero Red bottomAtom) (atomZero Red bottomAtom) := by
  intro n
  constructor
  · calc capZero Red bottomAtom (antichain n.1) (antichain n.2)
        = atomZero Red bottomAtom n +
            ∑ m with m < n, atomZero Red bottomAtom m := by
          rw [atomZero_spec Red bottomAtom n]
          ring
      _ = ∑ m with m ≤ n, atomZero Red bottomAtom m :=
          (sum_le_eq_add_sum_lt n _).symm
  · exact atomZero_spec Red bottomAtom n

open scoped Classical in
private theorem atom_eq_atomZero_of_valid {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] {p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T))}
    {Red : Bool → SourceFamily → ComponentSet → ℝ}
    (hRed : IsSingleTargetRedundancy p Red) (bottomAtom : ℝ)
    {atom : DoubleNode → ℝ} {cap : SourceFamily → SourceFamily → ℝ}
    (hatom : atom (∅, ∅) = bottomAtom) (hcap : IsDoubleRedundancy p Red cap)
    (hdec : IsAtomDecomposition cap atom) :
    atom = atomZero Red bottomAtom := by
  suffices h : ∀ (k : ℕ) (n : DoubleNode), n.1.card + n.2.card ≤ k →
      atom n = atomZero Red bottomAtom n from
    funext fun n ↦ h _ n le_rfl
  intro k
  induction k with
  | zero =>
      intro n hn
      have h0 : n.1.card + n.2.card = 0 := Nat.le_zero.mp hn
      have e1 : n.1 = ∅ := Finset.card_eq_zero.mp (by omega)
      have e2 : n.2 = ∅ := Finset.card_eq_zero.mp (by omega)
      have en : n = (∅, ∅) := Prod.ext_iff.mpr ⟨e1, e2⟩
      subst en
      rw [hatom]
      exact (atomZero_bottom Red bottomAtom).symm
  | succ k ih =>
      intro n hn
      have e1 := (hdec n).2
      have e2 := atomZero_spec Red bottomAtom n
      have hcapn := cap_eq_capZero_on_nodes hRed hcap hdec hatom n
      rw [e1, e2, hcapn]
      congr 1
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_filter] at hm
      have hlt := card_sum_lt_of_lt hm.2
      exact ih m (by omega)

private theorem univ_two : ({0, 1} : ComponentSet) = Finset.univ := by decide

private theorem le_topNode (m : DoubleNode) : m ≤ ({0, 1}, {0, 1}) := by
  rw [Prod.le_def]
  change m.1 ≤ {0, 1} ∧ m.2 ≤ {0, 1}
  rw [univ_two]
  exact ⟨Finset.subset_univ _, Finset.subset_univ _⟩

private noncomputable def reindexEquiv {S : Type*} [MeasurableSpace S] {s : ComponentSet}
    (hs : s = Finset.univ) : (Fin 2 → S) ≃ᵐ (↥s → S) where
  toEquiv :=
    { toFun := fun f i ↦ f ↑i
      invFun := fun g k ↦ g ⟨k, hs.symm ▸ Finset.mem_univ k⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ funext fun _ ↦ rfl }
  measurable_toFun := Measurable.of_eval fun i ↦ measurable_pi_apply (↑i : Fin 2)
  measurable_invFun :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (⟨k, hs.symm ▸ Finset.mem_univ k⟩ : ↥s)

private theorem klDiv_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    InformationTheory.klDiv (μ.map (e : X → Y)) (ν.map (e : X → Y)) =
      InformationTheory.klDiv μ ν := by
  apply le_antisymm
  · exact InformationTheory.klDiv_map_le μ ν e.measurable
  · have h1 : μ = (μ.map (e : X → Y)).map (e.symm : Y → X) := by
      rw [Measure.map_map e.symm.measurable e.measurable]
      have hid : (e.symm : Y → X) ∘ (e : X → Y) = id :=
        funext fun x ↦ e.symm_apply_apply x
      rw [hid, Measure.map_id]
    have h2 : ν = (ν.map (e : X → Y)).map (e.symm : Y → X) := by
      rw [Measure.map_map e.symm.measurable e.measurable]
      have hid : (e.symm : Y → X) ∘ (e : X → Y) = id :=
        funext fun x ↦ e.symm_apply_apply x
      rw [hid, Measure.map_id]
    conv_lhs => rw [h1, h2]
    exact InformationTheory.klDiv_map_le (μ.map (e : X → Y)) (ν.map (e : X → Y))
      e.symm.measurable

private theorem subsystemInformation_top {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] (p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T))) :
    subsystemInformation p {0, 1} {0, 1} =
      (InformationTheory.measureMutualInformation p).toReal := by
  set eX : (Fin 2 → S) ≃ᵐ (↥({0, 1} : ComponentSet) → S) :=
    reindexEquiv univ_two with heXdef
  set eY : (Fin 2 → T) ≃ᵐ (↥({0, 1} : ComponentSet) → T) :=
    reindexEquiv univ_two with heYdef
  set E : ((Fin 2 → S) × (Fin 2 → T)) ≃ᵐ
      ((↥({0, 1} : ComponentSet) → S) × (↥({0, 1} : ComponentSet) → T)) :=
    eX.prodCongr eY with hEdef
  have hEmatch : (fun z : (Fin 2 → S) × (Fin 2 → T) ↦
      ((fun i : ↥({0, 1} : ComponentSet) ↦ z.1 i),
        (fun j : ↥({0, 1} : ComponentSet) ↦ z.2 j))) = ⇑E := rfl
  have hμ' : (↑(p.map ⇑E) : Measure _) =
      Measure.map ⇑E ↑p := ProbabilityMeasure.toMeasure_map p
  have hfunfst : (Prod.fst ∘ ⇑E) = (⇑eX ∘ Prod.fst) := by
    rw [hEdef, heXdef]; rfl
  have hfunsnd : (Prod.snd ∘ ⇑E) = (⇑eY ∘ Prod.snd) := by
    rw [hEdef, heYdef]; rfl
  unfold subsystemInformation
  rw [hEmatch]
  unfold InformationTheory.measureMutualInformation
  rw [hμ']
  congr 1
  congr 1
  rw [Measure.map_map measurable_fst E.measurable,
    Measure.map_map measurable_snd E.measurable, hfunfst, hfunsnd,
    ← Measure.map_map eX.measurable measurable_fst,
    ← Measure.map_map eY.measurable measurable_snd,
    Measure.map_prod_map
      (Measure.map (Prod.fst : ((Fin 2 → S) × (Fin 2 → T)) → (Fin 2 → S)) ↑p)
      (Measure.map (Prod.snd : ((Fin 2 → S) × (Fin 2 → T)) → (Fin 2 → T)) ↑p)
      eX.measurable eY.measurable]
  exact klDiv_map_equiv E (μ := ↑p)
    (ν := (Measure.map (Prod.fst : ((Fin 2 → S) × (Fin 2 → T)) → (Fin 2 → S)) ↑p).prod
      (Measure.map (Prod.snd : ((Fin 2 → S) × (Fin 2 → T)) → (Fin 2 → T)) ↑p))

open scoped Classical in
private theorem sum_atomZero {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T)))
    {Red : Bool → SourceFamily → ComponentSet → ℝ}
    (hRed : IsSingleTargetRedundancy p Red) (bottomAtom : ℝ) :
    (InformationTheory.measureMutualInformation p).toReal =
      ∑ n, atomZero Red bottomAtom n := by
  have htop : ∀ m : DoubleNode, m ≤ ({0, 1}, {0, 1}) := fun m ↦ le_topNode m
  have hdecomp := ((isAtomDecomposition_zero Red bottomAtom) ({0, 1}, {0, 1})).1
  rw [Finset.filter_true_of_mem (fun m _ ↦ htop m)] at hdecomp
  dsimp only at hdecomp
  rw [← hdecomp]
  have hanti :=
    antichain_mem_singleton (s := (({0, 1} : ComponentSet))) (by decide)
  rw [hanti]
  have h01 : (({0, 1} : ComponentSet)).Nonempty := by decide
  rw [capZero_singleton_both hRed h01 h01]
  exact (subsystemInformation_top p).symm

/-- **Fifteen for free.** Fix a single-target redundancy function and the bottom-to-bottom atom.
There is exactly one collection of sixteen atoms that has this bottom atom, is the Möbius inversion
of a double-redundancy function satisfying Axioms 1 and 2, and sums to $I(X; Y)$, the time-delayed
mutual information, giving Definition 1's ΦID for a Markov process.

The joint law `p` of adjacent past and future states is a probability measure on arbitrary
measurable state spaces, including continuous spaces. Total mutual information is assumed
finite. No finite-alphabet assumption is made. The conclusion depends only on the adjacent
law, so no Markov assumption is needed for these algebraic identities or uniqueness. The
input redundancy satisfies self-redundancy and subset equality, ensuring consistent singleton
compatibility. No sign constraint is imposed on atoms.

Source: P. A. M. Mediano et al., “Toward a unified taxonomy of information dynamics via
Integrated Information Decomposition”, PNAS 122(39) (2025), e2423297122,
Eqs. (5)–(11), Axioms 1–2, Definition 1 and Proposition 1,
https://doi.org/10.1073/pnas.2423297122. -/
public theorem existsUnique_fifteenForFree {S T : Type*}
    [MeasurableSpace S] [MeasurableSpace T]
    (p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T)))
    (hfiniteMI : InformationTheory.measureMutualInformation p ≠ ⊤)
    (Red : Bool → SourceFamily → ComponentSet → ℝ)
    (hRed : IsSingleTargetRedundancy p Red) (bottomAtom : ℝ) :
    ∃! atom : DoubleNode → ℝ,
      atom (∅, ∅) = bottomAtom ∧
      (∃ cap : SourceFamily → SourceFamily → ℝ,
        IsDoubleRedundancy p Red cap ∧ IsAtomDecomposition cap atom) ∧
      (InformationTheory.measureMutualInformation p).toReal = ∑ n, atom n
    := by
  -- The pinned statement assumes finite mutual information; the algebra below is unconditional.
  have _ := hfiniteMI
  refine ⟨atomZero Red bottomAtom, ⟨?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact atomZero_bottom Red bottomAtom
  · exact capZero Red bottomAtom
  · exact ⟨isDoubleRedundancy_capZero p hRed bottomAtom,
      isAtomDecomposition_zero Red bottomAtom⟩
  · exact sum_atomZero p hRed bottomAtom
  · intro atom' h'
    obtain ⟨hb, ⟨cap, hcap, hdec⟩, _⟩ := h'
    exact atom_eq_atomZero_of_valid hRed bottomAtom hb hcap hdec

end WantedExt.Biology.DoubleRedundancyWanted
