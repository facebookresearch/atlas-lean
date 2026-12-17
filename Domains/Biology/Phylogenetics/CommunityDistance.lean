/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sym
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Community distance and its expectation under random tip samples

For a finite tree `T` with real edge weights `w`, rooted at `root`, `tips T root` is its set of
tips (leaves), and `cost T hT w u v` is the total weight of the edges on the path between `u` and
`v`. For nonempty samples `A` and `B` of tips, the community distance `communityDistance` is the
mean path cost over the `|A| |B|` pairs of a tip of `A` and a tip of `B`.

## Main results

* `communityDistance`: the community distance, as its defining quotient.
* `Domains.Biology.Phylogenetics.CommunityDistance.expected_communityDistance`: the path cost is
  symmetric, and for `1 ≤ a, b ≤ s`, with `s` the number of tips, the average of the community
  distance over all pairs of an `a`-element and a `b`-element set of tips, the expectation for
  two independent uniformly random samples of those sizes, is `2 TC(T) / s²`, where the total
  path cost `TC(T)` sums the path costs over the unordered pairs of distinct tips.

## Implementation notes

The definitions keep the names, the namespace and the docstrings they had as wanted statements.
The expectation is the average `𝔼` over the finitely many equally likely pairs of samples, and
the sum over unordered pairs is the sum over `(tips T root).sym2` off the diagonal of the
symmetric function `Sym2.lift` of the path cost. As in the source's proof of Theorem 1,
linearity reduces the claim to the probability that a sample contains a given tip; here it is
written over ordered pairs: each ordered pair of tips `(u, v)` contributes `cost u v` times the
probabilities `a / s` and `b / s` that the two samples contain `u` and `v`, and the sum over the
ordered pairs is twice `TC(T)`, as the path cost is symmetric and vanishes on the diagonal. The
probability `a / s` is derived here: `C(s - 1, a - 1)` of the `C(s, a)` samples contain a given
tip.

## References

* C. Tsirogiannis and B. Sandel, "Fast computations for measures of phylogenetic beta
  diversity", PLoS ONE 11(4) (2016), e0151167, "Terminology and Notation" (p. 3), the total path
  cost, "The Community Distance" and Theorem 1 (p. 4), and the proof of Theorem 1 (p. 5),
  https://doi.org/10.1371/journal.pone.0151167.
-/

@[expose] public section

namespace WantedExt.Biology.CommunityDistanceWanted

open scoped BigOperators

/-- Leaves of a tree oriented away from `root`; a singleton tree's root is a leaf. -/
noncomputable def tips {V : Type*} [Fintype V] (T : SimpleGraph V) (root : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => if v = root then T.degree v = 0 else T.degree v = 1

/-- Sum of the edge weights along the unique simple path, with zero cost on the diagonal. -/
noncomputable def cost {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (w : Sym2 V → ℝ) (u v : V) : ℝ := by
  classical
  exact if u = v then 0 else (((hT.existsUnique_path u v).exists.choose).edges.map w).sum

-- The value is the defining quotient; the hypotheses on the tree, the weights and the samples
-- are the definition's domain and are not needed to write it down.
set_option linter.unusedVariables false in
/-- Community distance for two nonempty sets of tips of a finite rooted tree with strictly
positive edge weights is the mean path cost over all ordered cross-sample pairs. Samples may
have different sizes and may overlap; shared-tip diagonal pairs contribute zero. The returned
real value is constrained by the defining normalized double sum.

Source: C. Tsirogiannis and B. Sandel, "Fast computations for measures of phylogenetic beta
diversity", PLoS ONE 11(4) (2016), e0151167, "The Community Distance", p. 4, unnumbered display,
https://doi.org/10.1371/journal.pone.0151167. -/
noncomputable def communityDistance {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (root : V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ T.edgeSet, 0 < w e) (S A B : Finset V) (hS : S = tips T root)
    (hA : A ⊆ S) (hB : B ⊆ S) (hA_nonempty : A.Nonempty) (hB_nonempty : B.Nonempty)
    (a b : ℕ) (ha : A.card = a) (hb : B.card = b) :
    {cd : ℝ // cd = (∑ u ∈ A, ∑ v ∈ B, cost T hT w u v) / ((a : ℝ) * (b : ℝ))} :=
  ⟨(∑ u ∈ A, ∑ v ∈ B, cost T hT w u v) / ((a : ℝ) * (b : ℝ)), rfl⟩

end WantedExt.Biology.CommunityDistanceWanted

namespace Domains.Biology.Phylogenetics.CommunityDistance

open WantedExt.Biology.CommunityDistanceWanted
open scoped BigOperators

section Proof

variable {V : Type*}

-- The path cost vanishes on the diagonal.
private theorem cost_self (T : SimpleGraph V) (hT : T.IsTree) (w : Sym2 V → ℝ) (u : V) :
    cost T hT w u u = 0 := by
  unfold cost
  exact ite_eq_left rfl

/-- In any simple graph that is a tree, with arbitrary real weights on unordered edges,
the cost along the unique path from `u` to `v` equals that from `v` to `u`, including when
both endpoints coincide. Reversing a path only reverses the list of its edges.

Sources: Tsirogiannis and Sandel (2014), “Definitions and notation”, path cost,
https://doi.org/10.1186/1748-7188-9-15; symmetry is derived here. -/
theorem cost_comm (T : SimpleGraph V) (hT : T.IsTree) (w : Sym2 V → ℝ) (u v : V) :
    cost T hT w u v = cost T hT w v u := by
  unfold cost
  by_cases h : u = v
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    have hp := (hT.existsUnique_path u v).exists.choose_spec
    have hq := (hT.existsUnique_path v u).exists.choose_spec
    rw [(hT.existsUnique_path u v).unique hp hq.reverse, SimpleGraph.Walk.edges_reverse,
      List.map_reverse, List.sum_reverse]

-- An expectation over the attached sets of samples is the expectation over the samples.
private theorem expect_attach_attach (P Q : Finset (Finset V)) (F : Finset V → Finset V → ℝ) :
    𝔼 A ∈ P.attach, 𝔼 B ∈ Q.attach, F A B = 𝔼 A ∈ P, 𝔼 B ∈ Q, F A B := by
  have hinner : ∀ A : Finset V, 𝔼 B ∈ Q.attach, F A B = 𝔼 B ∈ Q, F A B := fun A => by
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_attach,
      Finset.sum_attach Q (F A)]
  simp only [hinner]
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_attach,
    Finset.sum_attach P (fun A => 𝔼 B ∈ Q, F A B)]

-- **A sample contains a given element with probability `r / s`.** Of the `C(s, r)` samples of
-- `r ≥ 1` elements of a set `S` of `s` elements, `C(s - 1, r - 1)` contain a given `u ∈ S`, and
-- `s C(s - 1, r - 1) = r C(s, r)`.
private theorem expect_mem_powersetCard [DecidableEq V] {S : Finset V} {u : V} (hu : u ∈ S)
    {r : ℕ} (hr : 0 < r) (hrs : r ≤ S.card) :
    𝔼 A ∈ S.powersetCard r, (if u ∈ A then (1 : ℝ) else 0) = r / S.card := by
  have hcount : ((S.powersetCard r).filter fun A => u ∈ A).card =
      (S.card - 1).choose (r - 1) := by
    have h := Finset.card_filter_powersetCard_subset {u} S r (Finset.singleton_subset_iff.2 hu)
      (by rw [Finset.card_singleton]; omega)
    simpa only [Finset.card_singleton, Finset.singleton_subset_iff] using h
  rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_powersetCard, hcount]
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hpos : (0 : ℝ) < ((n + 1).choose (k + 1) : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (by omega))
  rw [div_eq_div_iff hpos.ne' (by positivity)]
  have h := Nat.add_one_mul_choose_eq n k
  have h' : ((n : ℝ) + 1) * (n.choose k : ℝ) = ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast h
  push_cast
  linear_combination h'

-- **Sums over two random samples.** For `A` and `B` uniform on the `a`- and the `b`-element
-- subsets of `S`, the average of `∑ u ∈ A, ∑ v ∈ B, f u v` is
-- `(a / s) (b / s) ∑ u ∈ S, ∑ v ∈ S, f u v`.
private theorem expect_sum_sum_powersetCard (S : Finset V) (f : V → V → ℝ)
    {a b : ℕ} (ha : 0 < a) (has : a ≤ S.card) (hb : 0 < b) (hbs : b ≤ S.card) :
    𝔼 A ∈ S.powersetCard a, 𝔼 B ∈ S.powersetCard b, ∑ u ∈ A, ∑ v ∈ B, f u v =
      (a / S.card) * (b / S.card) * ∑ u ∈ S, ∑ v ∈ S, f u v := by
  classical
  have hsub : ∀ C : Finset V, C ⊆ S → ∀ g : V → ℝ,
      ∑ u ∈ C, g u = ∑ u ∈ S, (if u ∈ C then (1 : ℝ) else 0) * g u := by
    intro C hC g
    simp only [boole_mul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hC]
  have hrw : ∀ A ∈ S.powersetCard a, ∀ B ∈ S.powersetCard b,
      ∑ u ∈ A, ∑ v ∈ B, f u v = ∑ u ∈ S, ∑ v ∈ S,
        (if u ∈ A then (1 : ℝ) else 0) * ((if v ∈ B then (1 : ℝ) else 0) * f u v) := by
    intro A hA B hB
    rw [hsub A (Finset.mem_powersetCard.1 hA).1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hsub B (Finset.mem_powersetCard.1 hB).1, Finset.mul_sum]
  rw [Finset.expect_congr rfl fun A hA => Finset.expect_congr rfl fun B hB => hrw A hA B hB]
  simp only [Finset.expect_sum_comm, ← Finset.mul_expect, ← Finset.expect_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [expect_mem_powersetCard hu ha has, expect_mem_powersetCard hv hb hbs]
  ring

-- **Ordered and unordered pairs.** For `f` symmetric and zero on the diagonal, the sum of
-- `f u v` over the ordered pairs of elements of `S` is twice its sum over the unordered pairs of
-- distinct elements: each such pair `{u, v}` comes from the two ordered pairs `(u, v)` and
-- `(v, u)`.
private theorem sum_sum_eq_two_mul_sum_sym2 [DecidableEq V] (S : Finset V) (f : V → V → ℝ)
    (hsymm : ∀ u v, f u v = f v u) (hdiag : ∀ u, f u u = 0) :
    ∑ u ∈ S, ∑ v ∈ S, f u v = 2 * ∑ e ∈ S.sym2 with ¬ e.IsDiag, Sym2.lift ⟨f, hsymm⟩ e := by
  rw [← Finset.sum_product' S S f, ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag S), Finset.sum_diag]
  simp only [hdiag, Finset.sum_const_zero, zero_add]
  have hmaps : ∀ x ∈ S.offDiag, s(x.1, x.2) ∈ S.sym2.filter fun e => ¬ e.IsDiag := by
    intro x hx
    rw [Finset.mem_filter]
    exact ⟨Finset.mk_mem_sym2_iff.2 ⟨(Finset.mem_offDiag.1 hx).1, (Finset.mem_offDiag.1 hx).2.1⟩,
      Finset.not_isDiag_mk_of_mem_offDiag hx⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | h u v =>
    rw [Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at he
    obtain ⟨⟨hu, hv⟩, huv⟩ := he
    have hfib : (S.offDiag.filter fun x => s(x.1, x.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨-, hx⟩
        rcases Sym2.eq_iff.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext h1 h2)
        · exact Or.inr (Prod.ext h1 h2)
      · rintro (rfl | rfl)
        · exact ⟨⟨hu, hv, huv⟩, rfl⟩
        · exact ⟨⟨hv, hu, Ne.symm huv⟩, Sym2.eq_swap⟩
    have hne : ((u, v) : V × V) ≠ (v, u) := fun h => huv (Prod.ext_iff.1 h).1
    rw [hfib, Finset.sum_pair hne, Sym2.lift_mk, hsymm v u]
    ring

end Proof

/-- **Expected community distance of two random tip samples.** Let $T$ be a finite rooted tree
with real edge weights $w$, positive on its edges, let $S$ be its set of $s$ tips, the leaves of
$T$ oriented away from its root, and let $\mathrm{cost}(u, v)$ be the total weight of the edges on
the path between $u$ and $v$, with $\mathrm{cost}(u, u) = 0$. Then $\mathrm{cost}$ is
symmetric, so the total path cost

$$\mathrm{TC}(T) = \sum_{\{u, v\} \subseteq S} \mathrm{cost}(u, v),$$

the sum of the path costs over the unordered pairs of distinct tips, is well defined. For
$1 \le a, b \le s$, the average of the community distance $\mathrm{CD}(T, A, B)$ over all pairs
of an $a$-element set $A$ and a $b$-element set $B$ of tips, that is, its expectation when $A$
and $B$ are independent and uniformly distributed on the $a$-element and on the $b$-element sets
of tips, is

$$\mathbb{E}\,\mathrm{CD}(T, A, B) = \frac{2}{s^2}\,\mathrm{TC}(T),$$

whatever the sample sizes $a$ and $b$.

Source: C. Tsirogiannis and B. Sandel, "Fast computations for measures of phylogenetic beta
diversity", PLoS ONE 11(4) (2016), e0151167, https://doi.org/10.1371/journal.pone.0151167:
Theorem 1 (p. 4) and its proof (p. 5), with the total path cost $\mathrm{TC}(T)$ (p. 4). The
symmetry of the path cost and the probability $a/s$ that a uniform $a$-element sample of the
tips contains a given tip are derived here. -/
theorem expected_communityDistance {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (root : V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ T.edgeSet, 0 < w e) {a b : ℕ} (ha : 0 < a) (has : a ≤ (tips T root).card)
    (hb : 0 < b) (hbs : b ≤ (tips T root).card) :
    ∃ hsymm : ∀ u v, cost T hT w u v = cost T hT w v u,
      (𝔼 A ∈ ((tips T root).powersetCard a).attach,
          𝔼 B ∈ ((tips T root).powersetCard b).attach,
            (communityDistance T hT root w hw (tips T root) A B rfl
              (Finset.mem_powersetCard.1 A.2).1 (Finset.mem_powersetCard.1 B.2).1
              (Finset.card_pos.1 (Nat.lt_of_lt_of_eq ha (Finset.mem_powersetCard.1 A.2).2.symm))
              (Finset.card_pos.1 (Nat.lt_of_lt_of_eq hb (Finset.mem_powersetCard.1 B.2).2.symm))
              a b (Finset.mem_powersetCard.1 A.2).2 (Finset.mem_powersetCard.1 B.2).2).val) =
        2 / ((tips T root).card : ℝ) ^ 2 *
          ∑ e ∈ (tips T root).sym2 with ¬ e.IsDiag, Sym2.lift ⟨cost T hT w, hsymm⟩ e := by
  refine ⟨cost_comm T hT w, ?_⟩
  have hval : ∀ (A B : Finset V) (hA : A ⊆ tips T root) (hB : B ⊆ tips T root)
      (hAn : A.Nonempty) (hBn : B.Nonempty) (ha' : A.card = a) (hb' : B.card = b),
      (communityDistance T hT root w hw (tips T root) A B rfl hA hB hAn hBn a b ha' hb').val =
        (∑ u ∈ A, ∑ v ∈ B, cost T hT w u v) / ((a : ℝ) * (b : ℝ)) :=
    fun A B hA hB hAn hBn ha' hb' =>
      (communityDistance T hT root w hw (tips T root) A B rfl hA hB hAn hBn a b ha' hb').2
  simp only [hval]
  refine (expect_attach_attach _ _
    (fun A B => (∑ u ∈ A, ∑ v ∈ B, cost T hT w u v) / ((a : ℝ) * (b : ℝ)))).trans ?_
  simp only [← Finset.expect_div]
  rw [expect_sum_sum_powersetCard (tips T root) (cost T hT w) ha has hb hbs,
    sum_sum_eq_two_mul_sum_sym2 (tips T root) (cost T hT w) (cost_comm T hT w)
      (cost_self T hT w)]
  have hs : (0 : ℝ) < (tips T root).card := by exact_mod_cast (by omega : 0 < (tips T root).card)
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  field_simp

end Domains.Biology.Phylogenetics.CommunityDistance
