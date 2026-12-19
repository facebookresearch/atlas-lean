/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring

/-! # Enumeration by tree components

The children of a vertex in the component tree have distinct leaf-label sets. Every edge
leading to an internal child must be marked; edges leading to leaves may be marked. Once the
marked children are known, the one-component count uses *prescribed* reticulation labels.
It must not be multiplied by a second choice of those labels.
-/

@[expose] public section

namespace GalledTreeChild

/-- The fixed-label component multiplicity `B(n,k)` is zero for `n = 0`. For `n = m+1`,
it is the odd double factorial `(2m−1)‼` times the falling factorial `(m)_k` (with the first
factor one when `m = 0`). The falling factorial vanishes for `k > m`.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, (6) and Prop. 17(i),
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
def fixedLabelCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, k => (2 * m - 1).doubleFactorial * m.descFactorial k

open Classical in
/-- In a finite directed graph satisfying the conditions below, there are strictly fewer
vertices with two distinct parents than leaves. In a binary tree-child network this gives
at most `n−1` reticulations on `n` leaves, without needing the gall condition.

Hypothesis: the distinguished root has no parent.
Hypothesis: every non-leaf has a child for which it is the unique parent.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, Lemma 19;
the injection proof is given here, https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
theorem reticulations_lt_leaves {V : Type*} [Fintype V] (E : V → V → Prop) (root : V)
    (hroot : ∀ x, ¬ E x root)
    (hchild : ∀ x, (∃ y, E x y) → ∃ y, E x y ∧ ∀ z, E z y → z = x) :
    (Finset.univ.filter fun v => ∃ a b, a ≠ b ∧ E a v ∧ E b v).card <
      (Finset.univ.filter fun v => ¬ ∃ y, E v y).card := by
  let L := Finset.univ.filter fun v => ¬ ∃ y, E v y
  let R := Finset.univ.filter fun v => ∃ a b, a ≠ b ∧ E a v ∧ E b v
  change R.card < L.card
  have hr : root ∉ R := by
    intro h
    obtain ⟨a, _, _, ha, _⟩ := (Finset.mem_filter.mp h).2
    exact hroot a ha
  have sel (x : ↥(Lᶜ)) : ∃ y, E x.val y ∧ ∀ z, E z y → z = x.val := by
    apply hchild
    by_contra hy
    exact (Finset.mem_compl.mp x.property) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  choose f hf hu using sel
  have good (x : ↥(Lᶜ)) : f x ∈ (insert root R)ᶜ := by
    apply Finset.mem_compl.mpr
    intro h
    rcases Finset.mem_insert.mp h with he | he
    · exact hroot _ (he ▸ hf x)
    · obtain ⟨u, w, hne, h₁, h₂⟩ := (Finset.mem_filter.mp he).2
      exact hne ((hu x u h₁).trans (hu x w h₂).symm)
  let g (x : ↥(Lᶜ)) : ↥((insert root R)ᶜ) := ⟨f x, good x⟩
  have inj : Function.Injective g := by
    intro a b he
    have e : f a = f b := congrArg Subtype.val he
    exact Subtype.ext (hu b _ (e ▸ hf a))
  have h := Fintype.card_le_of_injective g inj
  have hR := Finset.card_le_univ (insert root R)
  simp only [Fintype.card_coe, Finset.card_compl, Finset.card_insert_of_notMem hr] at h
  rw [Finset.card_insert_of_notMem hr] at hR
  omega

/-- On `m+1` leaves the one-component weight for the maximal `m` prescribed reticulation
labels is positive, including the one-leaf tree when `m = 0`.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, Prop. 17(i), Lemma 19,
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
theorem fixedLabelCount_max_pos (m : ℕ) : 0 < fixedLabelCount (m + 1) m :=
  Nat.mul_pos (Nat.doubleFactorial_pos _) (Nat.descFactorial_pos.mpr (Nat.le_refl m))

private theorem even_factorization (m : ℕ) :
    (2 * m).factorial = (2 * m - 1).doubleFactorial * (2 ^ m * m.factorial) := by
  cases m with
  | zero => decide
  | succ m =>
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Nat.doubleFactorial_two_mul] at h
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    exact h.trans (Nat.mul_comm _ _)

/-- For `n = m+1` leaves, multiplying the component count for `k` prescribed reticulation
labels by `2^m (m−k)!` gives `(2m)!`, so the natural quotient is exact.

Hypothesis: `k ≤ m`.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, (6) and Prop. 17(i),
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
theorem fixedLabelCount_mul_denominator (m k : ℕ) (hk : k ≤ m) :
    fixedLabelCount (m + 1) k * (2 ^ m * (m - k).factorial) = (2 * m).factorial := by
  change ((2 * m - 1).doubleFactorial * m.descFactorial k) * _ = _
  rw [even_factorization, ← Nat.factorial_mul_descFactorial hk]
  ac_rfl

/-- The algebraic one-component weight with freely chosen reticulation labels is
`choose(n,k) B(n,k)`, zero outside `0 ≤ k < n`.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, (6),
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
def oneComponentCount (n k : ℕ) : ℕ := n.choose k * fixedLabelCount n k

/-- For `n = m+1` leaves, the algebraic weight `oneComponentCount (m+1) k` equals the binomial
choice of `k` reticulation labels times `(2m)! / (2^m (m−k)!)`. This is an identity between
two expressions for the weight, not an enumeration of DAG isomorphism classes.

Hypothesis: `k ≤ m`.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, Proposition 17(i),
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
theorem oneComponentCount_eq (m k : ℕ) (hk : k ≤ m) :
    oneComponentCount (m + 1) k =
      (m + 1).choose k * ((2 * m).factorial / (2 ^ m * (m - k).factorial)) := by
  rw [oneComponentCount, ← fixedLabelCount_mul_denominator m k hk,
    Nat.mul_div_cancel _ (Nat.mul_pos (pow_pos (by decide) _) (Nat.factorial_pos _))]

/-- At each vertex `v` of a finite family `V`, let `L v` be its finite set of leaf children
and `b v` its number of internal children. A decoration chooses a subset of the leaves to mark
and one of the fixed-label components for those marks and the `b v` compulsory marks. The
number of simultaneous decorations is the product of the local binomial sums. The empty
product includes the singleton-leaf tree.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, Proposition 15, (5),
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
theorem card_componentDecorations (V : Type*) [Fintype V] [DecidableEq V]
    (L : V → Type*) [∀ v, Fintype (L v)] (b : V → ℕ) :
    Fintype.card ((v : V) → (S : Finset (L v)) ×
        Fin (fixedLabelCount (b v + Fintype.card (L v)) (b v + S.card))) =
      ∏ v, ∑ j ∈ Finset.range (Fintype.card (L v) + 1),
        (Fintype.card (L v)).choose j * fixedLabelCount (b v + Fintype.card (L v)) (b v + j) := by
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro v _
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [← Finset.powerset_univ, Finset.sum_powerset]
  simp only [Finset.card_univ]
  apply Finset.sum_congr rfl
  intro j _
  simpa [nsmul_eq_mul] using
    Finset.sum_powersetCard j (Finset.univ : Finset (L v))
      (fun a => fixedLabelCount (b v + Fintype.card (L v)) (b v + a))

/-- A component tree on `n` leaf labels, encoded by its clusters: the family contains the
full label set and all singletons, does not contain the empty set, and any two clusters are
nested or disjoint. Thus children (maximal proper subclusters) are unordered and there are
no unary branch vertices. The planted root edge is not a separate cluster.

Sources: cluster representation of the labelled nonbinary trees in Chang, Fuchs and Yu,
*Galled Tree-Child Networks*, AofA 2024, Proposition 15,
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
abbrev ComponentHierarchy (n : ℕ) := {H : Finset (Finset (Fin n)) //
  Cslib.Bioinformatics.Phylogenetics.Splits.IsHierarchy Finset.univ H}

/-- For a component hierarchy and a cluster `a`, return the number of internal and leaf
children, respectively. Children are the maximal strict subclusters of `a`; singleton
children are leaves, and the others have size greater than one.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, Proposition 15,
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
def childProfile {n : ℕ} (T : ComponentHierarchy n) (a : Finset (Fin n)) : ℕ × ℕ :=
  let children := T.val.filter fun s => s ⊂ a ∧ ∀ t ∈ T.val, s ⊂ t → ¬ t ⊂ a
  ((children.filter fun s => 1 < s.card).card, (children.filter fun s => s.card = 1).card)

/-- The compressed presentations on `n` labels consist of a component hierarchy with a
local decoration at each nonsingleton cluster. If it has `b` internal and `l` leaf children,
a decoration is a subset `S` of those `l` leaf slots together with a choice of fixed-label
component among `B(b+l,b+|S|)` possibilities. Slots can be indexed by increasing least label.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, §2, Proposition 15,
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
abbrev DecoratedHierarchy (n : ℕ) :=
  (T : ComponentHierarchy n) × ((v : {a // a ∈ T.val ∧ 1 < a.card}) →
    (S : Finset (Fin (childProfile T v.val).2)) ×
      Fin (fixedLabelCount ((childProfile T v.val).1 + (childProfile T v.val).2)
        ((childProfile T v.val).1 + S.card)))

open Classical in
/-- For every leaf count `n`, the cardinality of the compressed presentations equals the
sum over the labelled component trees of the product over their internal vertices of
`∑ⱼ choose(l,j) B(b+l,b+j)`, where `b` and `l` are the internal and leaf child counts and
`0 ≤ j ≤ l`. There is no plane ordering or internal-vertex labelling factor.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, Proposition 15, (5),
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
theorem card_decoratedHierarchy (n : ℕ) :
    Fintype.card (DecoratedHierarchy n) = ∑ T : ComponentHierarchy n,
      ∏ v : {a // a ∈ T.val ∧ 1 < a.card},
        let p := childProfile T v.val
        ∑ j ∈ Finset.range (p.2 + 1), p.2.choose j * fixedLabelCount (p.1 + p.2) (p.1 + j) := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro T _
  simpa only [Fintype.card_pi, Fintype.card_sigma, Fintype.card_fin] using card_componentDecorations
    {a // a ∈ T.val ∧ 1 < a.card} (fun v => Fin (childProfile T v.val).2)
    (fun v => (childProfile T v.val).1)

/-- The labelled forest sum for `k` unordered nonempty blocks on `n` labels with weight `w`
per block size. On a nonempty label set, choosing the `j` companions of its least label gives
the binomial factor and leaves a forest on the complement.

Sources: derived here by grouping child subtrees in Chang, Fuchs and Yu, *Galled Tree-Child
Networks*, AofA 2024, §2, Proposition 15, https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
def forest (w : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else 0
  | _ + 1, 0 => 0
  | k + 1, n + 1 => ((List.range (n + 1)).map fun j =>
      n.choose j * w (j + 1) * forest w k (n - j)).sum

/-- Given child weights `w`, the nontrivial-root count at size `n` sums over the number `s`
of unmarked leaves (`1 ≤ s ≤ n`) and `k` unordered marked child blocks on the other labels,
with `s+k ≥ 2`. The weight is `choose(n,s) B(s+k,k)` times the labelled forest sum.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, §2, Proposition 15,
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
def rootCount (w : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((List.range n).map fun t =>
    let s := t + 1
    n.choose s * ((List.range (n - s + 1)).map fun k =>
      if 2 ≤ s + k then fixedLabelCount (s + k) k * forest w k (n - s) else 0).sum).sum

/-- The component-decomposition count with `n` labelled leaves (zero at `n = 0`, one at
`n = 1`). At a nontrivial root, choose `s ≥ 1` free leaf labels and partition the remaining
labels into `k` nonempty unordered child blocks, with `s+k ≥ 2`. Each block carries its own
decomposition and the root contributes `B(s+k,k)`. Separating the block containing the least
remaining label counts each partition once.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, §2, Proposition 15;
the root recursion regroups its component-tree sum, https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
def componentCount (n : ℕ) : ℕ :=
  let rec totals : ℕ → List ℕ
    | 0 => [0]
    | 1 => [1, 0]
    | m + 2 =>
      let previous := totals (m + 1)
      rootCount (fun j => previous[m + 1 - j]?.getD 0) (m + 2) :: previous
  (totals n).headD 0

/-- The first six positive-size values of the component-decomposition count, in order.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, Table 1,
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
theorem componentCount_first_six :
    [1, 2, 3, 4, 5, 6].map componentCount = [1, 3, 48, 1611, 87660, 6891615] := by
  decide +kernel

open PowerSeries

/-- The rational upper-bound branch series has zero constant term and coefficient
`OTC(n+1)/(n+1)!` at each positive `n`. Here `OTC(d)` sums the one-component multiplicities
for `0 ≤ k < d`. This series allows substitutions also at unmarked children and is used for
an upper bound, not for exact enumeration of the whole class.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, §4, Lemma 26,
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
noncomputable def branchSeries : PowerSeries ℚ := .mk fun n =>
  if n = 0 then 0 else
    (∑ k ∈ Finset.range (n + 1), (oneComponentCount (n + 1) k : ℚ)) / (n + 1).factorial

/-- The formal equation for the upper-bound decomposition has exactly one rational series
`U` with zero constant coefficient: `U = X + U A(U)`, where `A` is the one-component branch
series. This uses composition of formal series, not analytic convergence.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, Lemma 26;
uniqueness by compositional inversion, https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
theorem existsUnique_upperSeries : ∃! U : PowerSeries ℚ,
    constantCoeff U = 0 ∧ U = X + U * subst U branchSeries := by
  let P : PowerSeries ℚ := X - X * branchSeries
  have hP : constantCoeff P = 0 := by simp [P]
  have h₁ : IsUnit (coeff 1 P) := by
    simp [P, coeff_succ_X_mul, branchSeries]
  let U := P.substInvOfIsUnit h₁
  have hU : HasSubst U := HasSubst.substInvOfIsUnit P h₁
  have evalP (T : PowerSeries ℚ) (hT : HasSubst T) :
      subst T P = T - T * subst T branchSeries := by
    simp only [P, subst_sub hT, subst_mul hT, subst_X hT]
  refine ⟨U, ⟨constantCoeff_substInvOfIsUnit P h₁, ?_⟩, ?_⟩
  · have h := subst_substInvOfIsUnit_right P hP h₁
    change subst U P = X at h
    exact sub_eq_iff_eq_add.mp ((evalP U hU).symm.trans h)
  · rintro T ⟨hT, heq⟩
    have hs := HasSubst.of_constantCoeff_zero' hT
    apply eq_substInvOfIsUnit_of_subst_eq_X P hP h₁ hs
    rw [evalP T hs]
    exact sub_eq_iff_eq_add.mpr heq

end GalledTreeChild
