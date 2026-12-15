/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Antichain
public import MathlibExt.InformationTheory.ConditionalEntropy

/-!
# Double-redundancy lattice and the fifteen-for-free property

The four PID antichains and their product index the integrated information decomposition.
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

/-- The Williams–Beer relation on source families: $\alpha \le \beta$ iff every member of $\beta$
contains some member of $\alpha$, that is, for every $b \in \beta$ there is $a \in \alpha$ with
$a \subseteq b$. On antichains it is the Williams–Beer partial order; on arbitrary families it is
only a preorder. -/
def FamilyLE (α β : SourceFamily) : Prop :=
  ∀ b ∈ β, ∃ a ∈ α, a ⊆ b

/-- The encoding enumerates exactly the nonempty antichains of nonempty component subsets. -/
lemma antichain_range : ∀ α : SourceFamily,
    (IsSourceFamily α ∧ IsAntichain (· ⊆ ·) (α : Set ComponentSet)) ↔
      ∃! s : PIDNode, antichain s = α := by
  unfold IsSourceFamily IsAntichain Set.Pairwise ExistsUnique antichain
  simp only [Pi.compl_apply, compl_iff_not, Finset.mem_coe]
  decide

/-- Inclusion on the encoding is exactly the Williams–Beer order. -/
lemma antichain_le : ∀ s t : PIDNode,
    FamilyLE (antichain s) (antichain t) ↔ s ≤ t := by
  unfold FamilyLE antichain
  decide

/-- Source and target antichains, with the componentwise product lattice order. -/
abbrev DoubleNode := PIDNode × PIDNode

/-- The product lattice has sixteen nodes. -/
lemma card_doubleNode : Fintype.card DoubleNode = 16 := by
  decide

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
public theorem_wanted existsUnique_fifteenForFree {S T : Type*}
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

end WantedExt.Biology.DoubleRedundancyWanted
