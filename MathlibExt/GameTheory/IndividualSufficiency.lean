/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.BayesCorrelatedEquilibrium
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Individual sufficiency of information structures

Bergemann and Morris order information structures by individual sufficiency: $S$ is individually
sufficient for $S'$ when some combination of the two, an information structure whose signals are
pairs of signals of $S$ and $S'$ with the signal distributions of $S$ and $S'$ as marginals, makes
each player's probability of her signal in $S'$, conditional on the whole signal profile of $S$ and
the state, depend on her own signal in $S$ alone.

## Main results

* `IsIndividuallySufficient`: individual sufficiency.
* `isIndividuallySufficient_iff_exists_kernel`: individual sufficiency holds exactly when, in some
  combination, the joint probability of a player's signal in $S'$ with the signal profile of $S$
  is a fixed garbling of her own signal in $S$ times the probability of that profile.
* `isIndividuallySufficient_iff_blackwell`: with one player, individual sufficiency is
  Blackwell's sufficiency of experiments, the existence of a garbling $g$ with
  $\pi'(y \mid \theta) = \sum_x \pi(x \mid \theta) \, g(x)(y)$.

## Implementation notes

* As in `BayesCorrelatedEquilibrium`, signal profiles are dependent functions on the players, and
  the signal profiles of a combination are the functions `fun i => (t i, t' i)` for a pair of
  signal profiles `t` of `S` and `t'` of `S'`. The sum over the others' signals $t'_{-i}$ in the
  numerator of the conditional probability is the sum over the signal profiles $t'$ whose $i$-th
  signal is $t'_i$; the denominator is the sum over all $t'$, which the marginal condition makes
  $\pi(t \mid \theta)$.
* The garbling of the characterization is a family of probability vectors $g_i(t_i)$ on the
  signals of player $i$ in $S'$. The characterization needs some state: with no states every $S$
  is individually sufficient for every $S'$, while a garbling needs the signal sets of $S'$ to be
  nonempty.
* With one player, the signal sets are a single type each, and the player is the only element of
  `Unit`.

## References

* D. Bergemann and S. Morris, *Bayes correlated equilibrium and the comparison of information
  structures in games*, Theoretical Economics 11(2) (2016) 487–522, Section 2.2 (p. 494),
  Definition 4, and Section 3 (pp. 497–498), Definition 6 and the discussion following it. Read in
  the published version, open access under CC BY-NC 3.0.
* D. Bergemann and S. Morris, *The comparison of information structures in games: Bayes
  correlated equilibrium and individual sufficiency*, Cowles Foundation Discussion Paper 1909R,
  Yale University (2014) (not read).
* D. Blackwell, *Comparison of experiments*, Proceedings of the Second Berkeley Symposium on
  Mathematical Statistics and Probability, University of California Press (1951) 93–102
  (not read).
* D. Blackwell, *Equivalent comparisons of experiments*, Annals of Mathematical Statistics 24
  (1953) 265–272 (not read).
-/

@[expose] public section

namespace MathlibExt.GameTheory.BayesCorrelatedEquilibrium

open Finset

variable {ι : Type*} {T T' : ι → Type*} {Θ : Type*}
variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
  [∀ i, Fintype (T' i)] [∀ i, DecidableEq (T' i)]

/-- **Individual sufficiency of information structures.** Let $S$ and $S'$ be information
structures for a finite set of players and a set of states, with finite signal sets $T_i$ and
$T'_i$ and signal distributions $\pi$ and $\pi'$, where $\pi(t \mid \theta)$ is the probability of
the signal profile $t$ in the state $\theta$. Then $S$ is individually sufficient for $S'$ if there
is an information structure $S^*$ with signal sets $T_i \times T'_i$ and signal distribution
$\pi^*$ that is a combination of $S$ and $S'$, that is
$\sum_{t'} \pi^*((t, t') \mid \theta) = \pi(t \mid \theta)$ and
$\sum_t \pi^*((t, t') \mid \theta) = \pi'(t' \mid \theta)$ for all signal profiles $t$ of $S$
and $t'$ of $S'$ and all states $\theta$, such that for every player $i$ the conditional probability

$$\Pr(t'_i \mid t_i, t_{-i}, \theta) =
  \frac{\sum_{t'_{-i}} \pi^*((t_i, t_{-i}), (t'_i, t'_{-i}) \mid \theta)}
    {\sum_{\tilde t'_i, t'_{-i}} \pi^*((t_i, t_{-i}), (\tilde t'_i, t'_{-i}) \mid \theta)}$$

is independent of $t_{-i}$ and $\theta$ whenever the denominator is nonzero: any two signal
profiles of $S$ with the same signal of player $i$, in any two states, with nonzero denominators,
give the same conditional probability of each signal $t'_i$ of player $i$ in $S'$. Here $(t, t')$
is the signal profile of $S^*$ that gives each player $j$ the pair $(t_j, t'_j)$, $t_{-i}$ and
$t'_{-i}$ are the signals of the players other than $i$ in $S$ and in $S'$, and $\tilde t'_i$
ranges over the signals of player $i$ in $S'$.

Source: D. Bergemann and S. Morris, *Bayes correlated equilibrium and the comparison of
information structures in games*, Theoretical Economics 11(2) (2016) 487–522, Definition 4
(p. 494, combinations) and Definition 6 (p. 497), which are stated there for finitely many players
with finite signal sets and a finite set of states. -/
def IsIndividuallySufficient (S : InformationStructure ι T Θ) (S' : InformationStructure ι T' Θ) :
    Prop :=
  ∃ C : InformationStructure ι (fun i => T i × T' i) Θ,
    (∀ θ (t : ∀ i, T i), ∑ t' : ∀ i, T' i, C.signal θ (fun i => (t i, t' i)) = S.signal θ t) ∧
    (∀ θ (t' : ∀ i, T' i), ∑ t : ∀ i, T i, C.signal θ (fun i => (t i, t' i)) = S'.signal θ t') ∧
    ∀ i (t₁ t₂ : ∀ j, T j) (θ₁ θ₂ : Θ) (s : T' i), t₁ i = t₂ i →
      ∑ t' : ∀ j, T' j, C.signal θ₁ (fun j => (t₁ j, t' j)) ≠ 0 →
      ∑ t' : ∀ j, T' j, C.signal θ₂ (fun j => (t₂ j, t' j)) ≠ 0 →
      (∑ t' ∈ univ.filter (fun t' : ∀ j, T' j => t' i = s), C.signal θ₁ (fun j => (t₁ j, t' j))) /
          ∑ t' : ∀ j, T' j, C.signal θ₁ (fun j => (t₁ j, t' j)) =
        (∑ t' ∈ univ.filter (fun t' : ∀ j, T' j => t' i = s),
            C.signal θ₂ (fun j => (t₂ j, t' j))) /
          ∑ t' : ∀ j, T' j, C.signal θ₂ (fun j => (t₂ j, t' j))


/-! ### The garbling form -/

omit [∀ i, DecidableEq (T i)] in
-- The joint probability of a signal of player `i` in `S'` with a signal profile of `S` is
-- nonnegative.
private theorem num_nonneg (C : InformationStructure ι (fun i => T i × T' i) Θ) (i : ι)
    (t : ∀ j, T j) (θ : Θ) (s : T' i) :
    0 ≤ ∑ t' ∈ univ.filter (fun t' : ∀ j, T' j => t' i = s), C.signal θ (fun j => (t j, t' j)) :=
  sum_nonneg fun _ _ => (C.isDistribution_signal θ).1 _

omit [∀ i, DecidableEq (T i)] in
-- It is at most the probability of the signal profile of `S`.
private theorem num_le (C : InformationStructure ι (fun i => T i × T' i) Θ) (i : ι)
    (t : ∀ j, T j) (θ : Θ) (s : T' i) :
    ∑ t' ∈ univ.filter (fun t' : ∀ j, T' j => t' i = s), C.signal θ (fun j => (t j, t' j)) ≤
      ∑ t' : ∀ j, T' j, C.signal θ (fun j => (t j, t' j)) :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
    (C.isDistribution_signal θ).1 _

omit [∀ i, DecidableEq (T i)] in
-- Summed over the signals of player `i` in `S'`, it is the probability of the signal profile.
private theorem sum_num (C : InformationStructure ι (fun i => T i × T' i) Θ) (i : ι)
    (t : ∀ j, T j) (θ : Θ) :
    ∑ s : T' i, ∑ t' ∈ univ.filter (fun t' : ∀ j, T' j => t' i = s),
        C.signal θ (fun j => (t j, t' j)) =
      ∑ t' : ∀ j, T' j, C.signal θ (fun j => (t j, t' j)) :=
  sum_fiberwise univ (fun t' : ∀ j, T' j => t' i) _

omit [∀ i, DecidableEq (T i)] in
/-- **Individual sufficiency as a garbling.** Let $S$ and $S'$ be information structures for a
finite set of players and a nonempty set of states, with finite signal sets $T_i$ and $T'_i$ and
signal distributions $\pi$ and $\pi'$, where $\pi(t \mid \theta)$ is the probability of the signal
profile $t$ in the state $\theta$. Then $S$ is individually sufficient for $S'$ (some
combination of $S$ and $S'$ makes each player's conditional probability of her signal in $S'$,
given the signal profile of $S$ and the state, independent of the other players' signals in $S$
and of the state, wherever it is defined) if and only if there are an information structure
$S^*$ with signal sets $T_i \times T'_i$ and signal
distribution $\pi^*$ that is a combination of $S$ and $S'$, that is
$\sum_{t'} \pi^*((t, t') \mid \theta) = \pi(t \mid \theta)$ and
$\sum_t \pi^*((t, t') \mid \theta) = \pi'(t' \mid \theta)$ for all signal profiles and states,
and garblings $g_i$, probability vectors $g_i(t_i)$ on $T'_i$ for each player $i$ and signal
$t_i \in T_i$, such that for every player $i$, signal profile $t$ of $S$, state $\theta$ and signal
$t'_i \in T'_i$

$$\sum_{t'_{-i}} \pi^*((t_i, t_{-i}), (t'_i, t'_{-i}) \mid \theta) =
  g_i(t_i)(t'_i) \, \pi(t \mid \theta).$$

In words, each player's signal in $S'$ is a garbling of her own signal in $S$ that carries no
further information about the state or about the others' signals in $S$. Here $(t, t')$ is the
signal profile of $S^*$ that gives each player $j$ the pair $(t_j, t'_j)$, the profile
$t = (t_i, t_{-i})$ consists of the signal $t_i$ of player $i$ and the signals $t_{-i}$ of the
other players in $S$, and the sum runs over the signals $t'_{-i}$ of the other players in $S'$.

Source: derived here, for the discussion following Definition 6 (p. 497) of D. Bergemann and
S. Morris, *Bayes correlated equilibrium and the comparison of information structures in games*,
Theoretical Economics 11(2) (2016) 487–522, which says there, for finitely many players with
finite signal sets and a finite set of states, that a player's signal in the combination tells
nothing new about the state beyond her own signal, and nothing new about the others' signals. Its
footnote 6 cites D. Bergemann and S. Morris, *The comparison of information structures in games:
Bayes correlated equilibrium and individual sufficiency*, Cowles Foundation Discussion Paper
1909R (2014) (not read), for a third equivalent definition. -/
theorem isIndividuallySufficient_iff_exists_kernel [Nonempty Θ] (S : InformationStructure ι T Θ)
    (S' : InformationStructure ι T' Θ) :
    IsIndividuallySufficient S S' ↔ ∃ C : InformationStructure ι (fun i => T i × T' i) Θ,
      (∀ θ (t : ∀ i, T i), ∑ t' : ∀ i, T' i, C.signal θ (fun i => (t i, t' i)) = S.signal θ t) ∧
      (∀ θ (t' : ∀ i, T' i), ∑ t : ∀ i, T i, C.signal θ (fun i => (t i, t' i)) = S'.signal θ t') ∧
      ∃ g : ∀ i, T i → T' i → ℝ, (∀ i tᵢ s, 0 ≤ g i tᵢ s) ∧ (∀ i tᵢ, ∑ s, g i tᵢ s = 1) ∧
        ∀ i (t : ∀ j, T j) θ (s : T' i),
          ∑ t' ∈ univ.filter (fun t' : ∀ j, T' j => t' i = s),
              C.signal θ (fun j => (t j, t' j)) = g i (t i) s * S.signal θ t := by
  classical
  constructor
  · rintro ⟨C, h1, h2, hind⟩
    -- The signal sets of `S'` are nonempty, since `π'` is a probability vector in some state.
    have hne : ∀ i, Nonempty (T' i) := by
      intro i
      obtain ⟨θ₀⟩ := ‹Nonempty Θ›
      rcases (univ : Finset (∀ j, T' j)).eq_empty_or_nonempty with he | ⟨t', _⟩
      · have h := (S'.isDistribution_signal θ₀).2
        rw [he, sum_empty] at h
        exact absurd h zero_ne_one
      · exact ⟨t' i⟩
    -- The garbling: the conditional probability at a signal profile of positive probability with
    -- the given signal of player `i`, and a point mass where there is none.
    let g : ∀ i, T i → T' i → ℝ := fun i tᵢ s =>
      if h : ∃ (t : ∀ j, T j) (θ : Θ), t i = tᵢ ∧ S.signal θ t ≠ 0 then
        (∑ t' ∈ univ.filter (fun t' : ∀ j, T' j => t' i = s),
            C.signal h.choose_spec.choose (fun j => (h.choose j, t' j))) /
          S.signal h.choose_spec.choose h.choose
      else if s = (hne i).some then 1 else 0
    refine ⟨C, h1, h2, g, fun i tᵢ s => ?_, fun i tᵢ => ?_, fun i t θ s => ?_⟩
    · simp only [g]
      split_ifs with h
      · exact div_nonneg (num_nonneg C i _ _ s) ((S.isDistribution_signal _).1 _)
      · exact le_rfl.trans zero_le_one
      · exact le_rfl
    · simp only [g]
      split_ifs with h
      · rw [← sum_div, sum_num, h1]
        exact div_self h.choose_spec.choose_spec.2
      · simp
    · by_cases hz : S.signal θ t = 0
      · rw [hz, mul_zero]
        have := num_le C i t θ s
        rw [h1, hz] at this
        exact le_antisymm this (num_nonneg C i t θ s)
      · have hex : ∃ (t₀ : ∀ j, T j) (θ₀ : Θ), t₀ i = t i ∧ S.signal θ₀ t₀ ≠ 0 := ⟨t, θ, rfl, hz⟩
        simp only [g]
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        have h0 := hex.choose_spec.choose_spec
        have hi := hind i hex.choose t hex.choose_spec.choose θ s h0.1
          (by rw [h1]; exact h0.2) (by rw [h1]; exact hz)
        rw [h1, h1] at hi
        rw [hi]
        field_simp
  · rintro ⟨C, h1, h2, g, -, -, heq⟩
    refine ⟨C, h1, h2, fun i t₁ t₂ θ₁ θ₂ s h12 hd1 hd2 => ?_⟩
    rw [h1] at hd1 hd2 ⊢
    rw [h1, heq i t₁ θ₁ s, heq i t₂ θ₂ s, h12]
    field_simp

/-! ### One player: Blackwell's sufficiency -/

-- A sum over the signal profiles of a single player is a sum over her signals.
private theorem sum_unit {X : Type*} [Fintype X] (f : (Unit → X) → ℝ) :
    ∑ t, f t = ∑ x, f (fun _ => x) :=
  Fintype.sum_equiv (Equiv.funUnique Unit X) _ _ fun t => by
    congr 1

/-- **With one player, individual sufficiency is Blackwell's sufficiency.** Consider a single
player and a nonempty set of states. Let $S$ and $S'$ be information structures for that player,
with finite signal sets $X$ and $Y$ and signal distributions $\pi$ and $\pi'$, where
$\pi(x \mid \theta)$ is the probability of the signal $x$ in the state $\theta$. Then $S$ is
individually sufficient for $S'$ (some combination of $S$ and $S'$ makes the conditional
probability of the signal in $S'$, given the signal in $S$ and the state, independent of the
state, wherever it is defined) if and only if $S$ is sufficient for $S'$ in Blackwell's sense:
there is a garbling $g$, a probability vector $g(x)$ on $Y$ for each signal $x \in X$, such that
$\pi'(y \mid \theta) = \sum_{x \in X} \pi(x \mid \theta) \, g(x)(y)$ for every state $\theta$
and signal $y \in Y$.

Source: derived here, for the discussion following Definition 6 (p. 497) of D. Bergemann and
S. Morris, *Bayes correlated equilibrium and the comparison of information structures in games*,
Theoretical Economics 11(2) (2016) 487–522, which says there, for a finite set of states, that
with a single player individual sufficiency is the sufficiency order on experiments of
D. Blackwell, *Comparison of experiments*, Proceedings of the Second Berkeley Symposium on
Mathematical Statistics and Probability (1951) 93–102 (not read), and *Equivalent comparisons of
experiments*, Annals of Mathematical Statistics 24 (1953) 265–272 (not read). -/
theorem isIndividuallySufficient_iff_blackwell {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] [Nonempty Θ] (S : InformationStructure Unit (fun _ => X) Θ)
    (S' : InformationStructure Unit (fun _ => Y) Θ) :
    IsIndividuallySufficient S S' ↔ ∃ g : X → Y → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x, ∑ y, g x y = 1) ∧
      ∀ θ y, S'.signal θ (fun _ => y) = ∑ x, S.signal θ (fun _ => x) * g x y := by
  rw [isIndividuallySufficient_iff_exists_kernel]
  constructor
  · rintro ⟨C, -, h2, g, hg0, hg1, heq⟩
    refine ⟨g (), hg0 (), hg1 (), fun θ y => ?_⟩
    rw [← h2 θ (fun _ => y), sum_unit]
    refine sum_congr rfl fun x _ => ?_
    have h := heq () (fun _ => x) θ y
    have hfilter : univ.filter (fun t' : Unit → Y => t' () = y) = {fun _ => y} := by
      ext t'
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => funext fun u => by cases u; exact h, fun h => by rw [h]⟩
    rw [hfilter, sum_singleton] at h
    rw [h, mul_comm]
  · rintro ⟨g, hg0, hg1, hπ'⟩
    -- The combination that draws the signal of `S'` from the garbling of the signal of `S`.
    let C : InformationStructure Unit (fun _ => X × Y) Θ :=
      { signal := fun θ p => S.signal θ (fun _ => (p ()).1) * g (p ()).1 (p ()).2
        isDistribution_signal := fun θ => by
          refine ⟨fun p => mul_nonneg ((S.isDistribution_signal θ).1 _) (hg0 _ _), ?_⟩
          rw [sum_unit]
          change ∑ p : X × Y, S.signal θ (fun _ => p.1) * g p.1 p.2 = 1
          rw [Fintype.sum_prod_type]
          simp only [← mul_sum, hg1, mul_one]
          rw [← sum_unit (fun t => S.signal θ t)]
          exact (S.isDistribution_signal θ).2 }
    refine ⟨C, fun θ t => ?_, fun θ t' => ?_, fun _ => g, fun _ => hg0, fun _ => hg1,
      fun i t θ s => ?_⟩
    · change ∑ t' : Unit → Y, S.signal θ (fun _ => t ()) * g (t ()) (t' ()) = S.signal θ t
      rw [sum_unit, ← mul_sum, hg1, mul_one]
    · change ∑ t : Unit → X, S.signal θ (fun _ => t ()) * g (t ()) (t' ()) = S'.signal θ t'
      rw [sum_unit, show t' = fun _ => t' () from funext fun u => by cases u; rfl, hπ']
    · cases i
      have hfilter : univ.filter (fun t' : Unit → Y => t' () = s) = {fun _ => s} := by
        ext t'
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h => funext fun u => by cases u; exact h, fun h => by rw [h]⟩
      rw [hfilter, sum_singleton]
      change S.signal θ (fun _ => t ()) * g (t ()) s = g (t ()) s * S.signal θ t
      rw [show (fun _ : Unit => t ()) = t from funext fun u => by cases u; rfl, mul_comm]

end MathlibExt.GameTheory.BayesCorrelatedEquilibrium
