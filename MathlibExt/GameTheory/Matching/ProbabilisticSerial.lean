/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.RandomAssignment
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The probabilistic serial mechanism with quotas

Each object type is treated as a divisible good, of which there are as many units as its
quota. From time `0` to time `1` every agent eats, at unit speed, from his favorite object type
that is not yet used up, and moves on when it runs out; the probabilistic serial mechanism assigns
each agent the amounts he has eaten. The simultaneous eating algorithm computes this in steps, each
lasting until time `1` or until a type that some agent eats runs out.

## Main definitions

* `eatingStep S pr`: one step of the simultaneous eating algorithm, on states `(t, P)` of a time and
  the amounts eaten so far.
* `eatingState S pr k`: the state after `k` steps from `(0, 0)`; its times are the breakpoints of
  the algorithm.
* `probabilisticSerial S pr`: the probabilistic serial mechanism, the amounts eaten after `|N|`
  steps.

## Main results

* `eatingState_card_and_isMechanism_probabilisticSerial`: with at least one agent the time after
  `|N|` steps is `1` and later steps change nothing, every agent has eaten one unit, and the
  mechanism assigns a random assignment at every profile.

## Implementation notes

* The favorite type of an agent among the types not yet exhausted is a predicate
  (`IsFavorite`), not a choice: when some type is left, exactly one type satisfies it.
* The length of a step is the least element of a finite set of reals: `1 - t` and, for each type
  that some agent eats, its remaining supply divided by its number of eaters. All types attaining
  the least value run out in that step; at time `1` a step changes nothing.
* The bound on the number of steps follows the source's count: a step that ends before time `1`
  exhausts a type that was not exhausted before, every type has a supply of at least one unit, and
  by time `t < 1` the agents have eaten `|N| t < |N|` units in all.
* Public helpers: `IsFavorite`, `remaining`, `eaters`, `gaps` and `stepLength`.

## References

* T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, *Two axiomatic approaches to the
  probabilistic serial mechanism*, Theoretical Economics 9 (2014), 253–277 (the version read: the
  published open-access version), Section 2 (the model) and Section 4 (the simultaneous eating
  algorithm, p. 260).
* A. Bogomolnaia and H. Moulin, *A new solution to the random assignment problem*, Journal of
  Economic Theory 100 (2001), 295–328 (not read).
-/

@[expose] public section

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.RandomAssignment

namespace MathlibExt.GameTheory.Matching.ProbabilisticSerial

variable {N A : Type*} [Fintype N] [Fintype A]

-- Helper: `a` is the favorite type of the preference `r` among the types of `R`: `a ∈ R`, and `a`
-- is preferred to every other type of `R` (`r.lt a b` means that `a` is preferred to `b`).
@[nolint docBlame]
def IsFavorite (r : StrictTotalOrder A) (R : Finset A) (a : A) : Prop :=
  a ∈ R ∧ ∀ b ∈ R, b ≠ a → r.lt a b

-- Helper: the types not yet exhausted when the agents have eaten the amounts `P`.
@[nolint docBlame]
noncomputable def remaining (S : Supply N A) (P : N → A → ℝ) : Finset A := by
  classical exact univ.filter fun a => ∑ i, P i a < S.quota a

-- Helper: the number of agents whose favorite type in `R` is `a`.
@[nolint docBlame]
noncomputable def eaters (pr : N → StrictTotalOrder A) (R : Finset A) (a : A) : ℕ := by
  classical exact #(univ.filter fun i => IsFavorite (pr i) R a)

-- Helper: for each type not yet exhausted that some agent eats, the time until it runs out, its
-- remaining supply divided by its number of eaters.
@[nolint docBlame]
noncomputable def gaps (S : Supply N A) (pr : N → StrictTotalOrder A) (P : N → A → ℝ) :
    Finset ℝ := by
  classical exact
    (((remaining S P).filter fun a => 0 < eaters pr (remaining S P) a).image
      fun a => ((S.quota a : ℝ) - ∑ i, P i a) / (eaters pr (remaining S P) a : ℝ))

-- Helper: the length of the step from the state `(t, P)`, the least of `1 - t` and the times until
-- the types that some agent eats run out.
@[nolint docBlame]
noncomputable def stepLength (S : Supply N A) (pr : N → StrictTotalOrder A) (t : ℝ)
    (P : N → A → ℝ) : ℝ := by
  classical exact (insert (1 - t) (gaps S pr P)).min' (insert_nonempty _ _)

/-- **Step of the simultaneous eating algorithm with quotas.** Let $N$ be a finite set of agents
and $A$ a finite set of object types, where each type $a$ has a supply $q_a \ge 1$ of identical
copies, an integer, with $\sum_a q_a \ge |N|$, and let each agent $i$ have a strict preference
$\succ_i$ over $A$. A state is a pair $(t, P)$ of a
time $t$ and a matrix $P = [P_{i,a}]$ of the amounts of each type $a$ that each agent $i$ has
eaten. At a state $(t, P)$, let $R$ be the set of the types $a$ that are not yet exhausted,
$\sum_i P_{i,a} < q_a$. Agent $i$ eats from his favorite type in $R$, the type $a \in R$ with
$a \succ_i b$ for every other $b \in R$, and $n_a$ is the number of agents who eat from $a$; if $R$
is empty, no agent eats. The step lasts

$$
\Delta = \min\Bigl(\{1 - t\} \cup \Bigl\{\frac{q_a - \sum_i P_{i,a}}{n_a} : a \in R,\
  n_a > 0\Bigr\}\Bigr),
$$

until time $1$ or until the first type that some agent eats runs out, every agent eating at unit
speed, and it leads to the state $(t + \Delta, P')$, where $P'_{i,a} = P_{i,a} + \Delta$ if agent
$i$ eats from $a$ and $P'_{i,a} = P_{i,a}$ otherwise.

Source: introduced here, for the steps of the simultaneous eating algorithm of T. Hashimoto,
D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, "Two axiomatic approaches to the probabilistic
serial mechanism", Theoretical Economics 9 (2014), 253–277 (the version read: the published
open-access version), Section 4, p. 260, which describes them in words, each lasting until a type
is completely exhausted, for agents with strict preferences and supplies of at least one copy of
each type and of at least $|N|$ copies in all. -/
noncomputable def eatingStep (S : Supply N A) (pr : N → StrictTotalOrder A)
    (st : ℝ × (N → A → ℝ)) : ℝ × (N → A → ℝ) := by
  classical exact
    (st.1 + stepLength S pr st.1 st.2, fun i a => st.2 i a +
      if IsFavorite (pr i) (remaining S st.2) a then stepLength S pr st.1 st.2 else 0)

/-- **States of the simultaneous eating algorithm with quotas.** Let $N$ be a finite set of agents
and $A$ a finite set of object types, where each type $a$ has a supply $q_a \ge 1$ of identical
copies, an integer, with $\sum_a q_a \ge |N|$, and let each agent $i$ have a strict preference
$\succ_i$ over $A$. From the state $(0, 0)$, at time $0$ with nothing eaten, the simultaneous
eating algorithm takes steps. At a state $(t, P)$ of a time $t$ and the amounts $P_{i,a}$ of each
type $a$ that each agent $i$ has eaten, let $R$ be the set of the types not yet exhausted, those
with $\sum_i P_{i,a} < q_a$; agent $i$ eats from his favorite type in $R$, the type $a \in R$ with
$a \succ_i b$ for every other $b \in R$, and $n_a$ is the number of agents who eat from $a$. Every
agent eats at unit speed for the time
$\Delta = \min(\{1 - t\} \cup \{(q_a - \sum_i P_{i,a}) / n_a : a \in R,\ n_a > 0\})$, which leads to
the state $(t + \Delta, P')$ with $P'_{i,a} = P_{i,a} + \Delta$ if agent $i$ eats from $a$ and
$P'_{i,a} = P_{i,a}$ otherwise. The state after $k$ steps is $(\tau_k, P^{(k)})$; the times
$\tau_0 = 0, \tau_1, \tau_2, \dots$ are the breakpoints of the algorithm.

Source: introduced here, for the simultaneous eating algorithm of T. Hashimoto, D. Hirata,
O. Kesten, M. Kurino and M. U. Ünver, "Two axiomatic approaches to the probabilistic serial
mechanism", Theoretical Economics 9 (2014), 253–277 (the version read: the published open-access
version), Section 4, p. 260, which is stated there for agents with strict preferences and supplies
of at least one copy of each type and of at least $|N|$ copies in all. -/
noncomputable def eatingState (S : Supply N A) (pr : N → StrictTotalOrder A) (k : ℕ) :
    ℝ × (N → A → ℝ) :=
  (eatingStep S pr)^[k] (0, 0)

/-- **Probabilistic serial mechanism with quotas.** Let $N$ be a finite set of agents and $A$ a
finite set of object types, where each type $a$ has a supply $q_a \ge 1$ of identical copies, an
integer, with $\sum_a q_a \ge |N|$, and let each agent $i$ have a strict preference $\succ_i$ over
$A$, forming the profile $\succ$. Each type $a$ is treated as a divisible good, of which there are
$q_a$ units. The simultaneous eating algorithm starts at time $0$ with nothing eaten. At a time $t$,
with amounts $P_{i,a}$ of each type $a$ eaten by each agent $i$, let $R$ be the set of the types not
yet exhausted, those with $\sum_i P_{i,a} < q_a$; agent $i$ eats from his favorite type in $R$, the
type $a \in R$ with $a \succ_i b$ for every other $b \in R$, and $n_a$ is the number of agents who
eat from $a$. Every agent eats at unit speed for the time
$\Delta = \min(\{1 - t\} \cup \{(q_a - \sum_i P_{i,a}) / n_a : a \in R,\ n_a > 0\})$, which ends
the step. The probabilistic serial mechanism $\mathrm{PS}$ maps the profile $\succ$ to the matrix
$\mathrm{PS}(\succ)$ whose entry $\mathrm{PS}_{i,a}(\succ)$ is the amount of type $a$ that agent $i$
has eaten after $|N|$ steps.

Source: introduced here, for the probabilistic serial mechanism of T. Hashimoto, D. Hirata,
O. Kesten, M. Kurino and M. U. Ünver, "Two axiomatic approaches to the probabilistic serial
mechanism", Theoretical Economics 9 (2014), 253–277 (the version read: the published open-access
version), Section 4, p. 260, where it is the amount eaten when the algorithm stops, which they
state happens within $|N|$ steps, for agents with strict preferences and supplies of at least one
copy of each type and of at least $|N|$ copies in all.

Source: A. Bogomolnaia and H. Moulin, "A new solution to the random assignment problem", Journal of
Economic Theory 100 (2001), 295–328 (not read). -/
noncomputable def probabilisticSerial (S : Supply N A) (pr : N → StrictTotalOrder A) :
    N → A → ℝ :=
  (eatingState S pr (Fintype.card N)).2

section Proofs

variable {S : Supply N A} {pr : N → StrictTotalOrder A}

omit [Fintype A] in
-- A nonempty set of types has a favorite type.
private theorem exists_isFavorite (r : StrictTotalOrder A) {R : Finset A} (hR : R.Nonempty) :
    ∃ a, IsFavorite r R a := by
  classical
  induction R using Finset.induction_on with
  | empty => exact absurd hR (by simp)
  | @insert x R hx ih =>
    rcases R.eq_empty_or_nonempty with rfl | hne
    · refine ⟨x, mem_insert_self _ _, fun b hb hbx => ?_⟩
      rw [insert_empty, mem_singleton] at hb
      exact absurd hb hbx
    · obtain ⟨a, ha, hfav⟩ := ih hne
      have hxa : x ≠ a := fun h => hx (h ▸ ha)
      rcases r.total hxa with hlt | hlt
      · refine ⟨x, mem_insert_self _ _, fun b hb hbx => ?_⟩
        rcases mem_insert.mp hb with rfl | hb
        · exact absurd rfl hbx
        · rcases eq_or_ne b a with rfl | hba
          · exact hlt
          · exact r.trans hlt (hfav b hb hba)
      · refine ⟨a, mem_insert_of_mem ha, fun b hb hba => ?_⟩
        rcases mem_insert.mp hb with rfl | hb
        · exact hlt
        · exact hfav b hb hba

omit [Fintype A] in
-- The favorite type is unique.
private theorem isFavorite_unique {r : StrictTotalOrder A} {R : Finset A} {a b : A}
    (ha : IsFavorite r R a) (hb : IsFavorite r R b) : a = b := by
  by_contra h
  exact r.irrefl a (r.trans (ha.2 b hb.1 (Ne.symm h)) (hb.2 a ha.1 h))

open Classical in
-- In a nonempty set of types, an agent eats from exactly one type.
private theorem card_isFavorite (r : StrictTotalOrder A) {R : Finset A} (hR : R.Nonempty) :
    #(univ.filter fun a => IsFavorite r R a) = 1 := by
  obtain ⟨a, ha⟩ := exists_isFavorite r hR
  rw [card_eq_one]
  refine ⟨a, ?_⟩
  ext b
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun hb => isFavorite_unique hb ha, fun h => h ▸ ha⟩

private theorem mem_remaining {P : N → A → ℝ} {a : A} :
    a ∈ remaining S P ↔ ∑ i, P i a < S.quota a := by
  simp [remaining]

private theorem stepLength_le_one_sub (t : ℝ) (P : N → A → ℝ) : stepLength S pr t P ≤ 1 - t := by
  unfold stepLength
  exact min'_le _ _ (mem_insert_self _ _)

private theorem stepLength_le_gap {t : ℝ} {P : N → A → ℝ} {a : A} (ha : a ∈ remaining S P)
    (hn : 0 < eaters pr (remaining S P) a) :
    stepLength S pr t P ≤ ((S.quota a : ℝ) - ∑ i, P i a) / (eaters pr (remaining S P) a : ℝ) := by
  unfold stepLength
  refine min'_le _ _ (mem_insert_of_mem ?_)
  unfold gaps
  apply mem_image_of_mem
  rw [mem_filter]
  exact ⟨ha, hn⟩

private theorem stepLength_nonneg {t : ℝ} (ht : t ≤ 1) (P : N → A → ℝ) :
    0 ≤ stepLength S pr t P := by
  unfold stepLength
  refine le_min' _ _ _ fun y hy => ?_
  rcases mem_insert.mp hy with rfl | hy
  · linarith
  · unfold gaps at hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    rw [mem_filter, mem_remaining] at ha
    exact div_nonneg (by linarith [ha.1]) (Nat.cast_nonneg _)

private theorem exists_eq_gap {t : ℝ} {P : N → A → ℝ} (h : stepLength S pr t P < 1 - t) :
    ∃ a ∈ remaining S P, 0 < eaters pr (remaining S P) a ∧
      stepLength S pr t P = ((S.quota a : ℝ) - ∑ i, P i a) / (eaters pr (remaining S P) a : ℝ) := by
  have hmem : stepLength S pr t P ∈ insert (1 - t) (gaps S pr P) := by
    unfold stepLength
    exact min'_mem _ _
  rcases mem_insert.mp hmem with he | hg
  · exact absurd he (ne_of_lt h)
  · unfold gaps at hg
    obtain ⟨a, ha, he⟩ := mem_image.mp hg
    rw [mem_filter] at ha
    exact ⟨a, ha.1, ha.2, he.symm⟩

omit [Fintype A] in
-- An agent eats from a type only if it is not yet exhausted.
private theorem mem_of_eaters_pos {R : Finset A} {a : A} (h : 0 < eaters pr R a) : a ∈ R := by
  classical
  unfold eaters at h
  obtain ⟨i, hi⟩ := card_pos.mp h
  exact (mem_filter.mp hi).2.1

-- The column sums after a step.
private theorem sum_eatingStep_col (st : ℝ × (N → A → ℝ)) (a : A) :
    ∑ i, (eatingStep S pr st).2 i a =
      ∑ i, st.2 i a + eaters pr (remaining S st.2) a * stepLength S pr st.1 st.2 := by
  classical
  simp only [eatingStep, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, eaters]

open Classical in
-- The row sums after a step.
private theorem sum_eatingStep_row (st : ℝ × (N → A → ℝ)) (i : N) :
    ∑ a, (eatingStep S pr st).2 i a = ∑ a, st.2 i a +
      #(univ.filter fun a => IsFavorite (pr i) (remaining S st.2) a) *
        stepLength S pr st.1 st.2 := by
  simp only [eatingStep, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]

-- The invariant of the algorithm: the time lies in `[0, 1]`, the amounts eaten are nonnegative,
-- no type is eaten beyond its supply, and every agent has eaten as much as the time.
private def Inv (S : Supply N A) (st : ℝ × (N → A → ℝ)) : Prop :=
  0 ≤ st.1 ∧ st.1 ≤ 1 ∧ (∀ i a, 0 ≤ st.2 i a) ∧ (∀ a, ∑ i, st.2 i a ≤ S.quota a) ∧
    ∀ i, ∑ a, st.2 i a = st.1

-- Before time `1`, with at least one agent, some type is not yet exhausted.
private theorem remaining_nonempty [Nonempty N] {st : ℝ × (N → A → ℝ)} (h : Inv S st)
    (ht : st.1 < 1) : (remaining S st.2).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hge : ∀ a, (S.quota a : ℝ) ≤ ∑ i, st.2 i a := fun a => by
    by_contra hlt
    push Not at hlt
    have : a ∈ remaining S st.2 := mem_remaining.mpr hlt
    rw [hne] at this
    exact absurd this (notMem_empty a)
  have h1 : ((Fintype.card N : ℕ) : ℝ) ≤ ∑ a, (S.quota a : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr S.card_le_sum
  have h2 : ∑ a, (S.quota a : ℝ) ≤ ∑ a, ∑ i, st.2 i a := sum_le_sum fun a _ => hge a
  have h3 : ∑ a, ∑ i, st.2 i a = Fintype.card N * st.1 := by
    rw [sum_comm]
    simp only [h.2.2.2.2, sum_const, card_univ, nsmul_eq_mul]
  have hN : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  nlinarith

private theorem inv_init : Inv S ((0 : ℝ), (0 : N → A → ℝ)) := by
  refine ⟨le_rfl, zero_le_one, fun _ _ => le_rfl, fun a => ?_, fun _ => by simp⟩
  simp only [Pi.zero_apply, sum_const_zero]
  exact Nat.cast_nonneg _

private theorem inv_eatingStep {st : ℝ × (N → A → ℝ)} (h : Inv S st) :
    Inv S (eatingStep S pr st) := by
  obtain ⟨h0, h1, hP, hcol, hrow⟩ := h
  have hΔ0 := stepLength_nonneg (S := S) (pr := pr) h1 st.2
  have hΔ1 := stepLength_le_one_sub (S := S) (pr := pr) st.1 st.2
  refine ⟨?_, ?_, fun i a => ?_, fun a => ?_, fun i => ?_⟩
  · simp only [eatingStep]
    linarith
  · simp only [eatingStep]
    linarith
  · simp only [eatingStep]
    split_ifs <;> linarith [hP i a]
  · rw [sum_eatingStep_col]
    rcases Nat.eq_zero_or_pos (eaters pr (remaining S st.2) a) with hn | hn
    · rw [hn, Nat.cast_zero, zero_mul, add_zero]
      exact hcol a
    · have ha := mem_of_eaters_pos hn
      have hle := stepLength_le_gap (t := st.1) ha hn
      have hnr : (0 : ℝ) < eaters pr (remaining S st.2) a := by exact_mod_cast hn
      rw [le_div_iff₀ hnr] at hle
      linarith
  · rw [sum_eatingStep_row, hrow i]
    change st.1 + _ = st.1 + stepLength S pr st.1 st.2
    rcases hΔ0.lt_or_eq with hpos | hzero
    · have : Nonempty N := ⟨i⟩
      have hR := remaining_nonempty ⟨h0, h1, hP, hcol, hrow⟩ (by linarith)
      rw [card_isFavorite (pr i) hR, Nat.cast_one, one_mul]
    · rw [← hzero, mul_zero]

private theorem inv_eatingState (k : ℕ) : Inv S (eatingState S pr k) := by
  induction k with
  | zero => exact inv_init
  | succ k ih =>
    rw [eatingState, Function.iterate_succ_apply']
    exact inv_eatingStep ih

private theorem eatingState_succ (k : ℕ) :
    eatingState S pr (k + 1) = eatingStep S pr (eatingState S pr k) := by
  rw [eatingState, Function.iterate_succ_apply']
  rfl

-- At time `1` a step changes nothing.
private theorem eatingStep_of_eq_one {st : ℝ × (N → A → ℝ)} (h : Inv S st) (ht : st.1 = 1) :
    eatingStep S pr st = st := by
  have hΔ : stepLength S pr st.1 st.2 = 0 := le_antisymm
    (by linarith [stepLength_le_one_sub (S := S) (pr := pr) st.1 st.2])
    (stepLength_nonneg h.2.1 st.2)
  simp only [eatingStep, hΔ, add_zero, ite_self]

-- A step that ends before time `1` exhausts a type that was not yet exhausted.
private theorem card_remaining_lt {st : ℝ × (N → A → ℝ)} (h : Inv S st)
    (ht : (eatingStep S pr st).1 < 1) :
    #(remaining S (eatingStep S pr st).2) < #(remaining S st.2) := by
  have hlt : stepLength S pr st.1 st.2 < 1 - st.1 := by
    simp only [eatingStep] at ht
    linarith
  obtain ⟨a, ha, hn, he⟩ := exists_eq_gap hlt
  refine card_lt_card ⟨fun b hb => ?_, fun hsub => ?_⟩
  · rw [mem_remaining] at hb ⊢
    rw [sum_eatingStep_col] at hb
    have := mul_nonneg (Nat.cast_nonneg (eaters pr (remaining S st.2) b))
      (stepLength_nonneg (S := S) (pr := pr) h.2.1 st.2)
    linarith
  · have hmem := mem_remaining.mp (hsub ha)
    rw [sum_eatingStep_col, he] at hmem
    have hnr : (eaters pr (remaining S st.2) a : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [mul_div_cancel₀ _ hnr] at hmem
    linarith

-- The times of the states increase.
private theorem fst_le_fst_succ (k : ℕ) :
    (eatingState S pr k).1 ≤ (eatingState S pr (k + 1)).1 := by
  rw [eatingState_succ]
  simp only [eatingStep]
  linarith [stepLength_nonneg (S := S) (pr := pr) (inv_eatingState (S := S) (pr := pr) k).2.1
    (eatingState S pr k).2]

-- Before time `1`, after `k` steps at least `k` types are exhausted.
private theorem le_card_exhausted (k : ℕ) (hk : (eatingState S pr k).1 < 1) :
    k ≤ #(univ.filter fun a => ¬ (∑ i, (eatingState S pr k).2 i a < S.quota a)) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : (eatingState S pr k).1 < 1 := lt_of_le_of_lt (fst_le_fst_succ k) hk
    have hlt := card_remaining_lt (pr := pr) (inv_eatingState (S := S) (pr := pr) k)
      (by rw [← eatingState_succ]; exact hk)
    rw [← eatingState_succ] at hlt
    have e1 := card_filter_add_card_filter_not (s := (univ : Finset A))
      (p := fun a => ∑ i, (eatingState S pr k).2 i a < S.quota a)
    have e2 := card_filter_add_card_filter_not (s := (univ : Finset A))
      (p := fun a => ∑ i, (eatingState S pr (k + 1)).2 i a < S.quota a)
    have r1 : remaining S (eatingState S pr k).2 =
        univ.filter fun a => ∑ i, (eatingState S pr k).2 i a < S.quota a := by
      ext a; simp [mem_remaining]
    have r2 : remaining S (eatingState S pr (k + 1)).2 =
        univ.filter fun a => ∑ i, (eatingState S pr (k + 1)).2 i a < S.quota a := by
      ext a; simp [mem_remaining]
    rw [r1, r2] at hlt
    have := ih hk'
    omega

-- With at least one agent, the time after `|N|` steps is `1`.
private theorem fst_eatingState_card [Nonempty N] :
    (eatingState S pr (Fintype.card N)).1 = 1 := by
  obtain ⟨h0, h1, hP, hcol, hrow⟩ := inv_eatingState (S := S) (pr := pr) (Fintype.card N)
  by_contra hne
  have ht : (eatingState S pr (Fintype.card N)).1 < 1 := lt_of_le_of_ne h1 hne
  set P := (eatingState S pr (Fintype.card N)).2
  set E := univ.filter fun a => ¬ (∑ i, P i a < S.quota a)
  have hE : Fintype.card N ≤ #E := le_card_exhausted _ ht
  have hsum : ∑ a, ∑ i, P i a = Fintype.card N * (eatingState S pr (Fintype.card N)).1 := by
    rw [sum_comm]
    simp only [hrow, sum_const, card_univ, nsmul_eq_mul]
  have hEq : ((#E : ℕ) : ℝ) ≤ ∑ a ∈ E, (S.quota a : ℝ) := by
    calc ((#E : ℕ) : ℝ) = ∑ _a ∈ E, (1 : ℝ) := by simp
      _ ≤ ∑ a ∈ E, (S.quota a : ℝ) :=
          sum_le_sum fun a _ => by exact_mod_cast S.quota_pos a
  have hEP : ∑ a ∈ E, (S.quota a : ℝ) ≤ ∑ a ∈ E, ∑ i, P i a :=
    sum_le_sum fun a ha => by
      have := (mem_filter.mp ha).2
      push Not at this
      exact this
  have hPsub : ∑ a ∈ E, ∑ i, P i a ≤ ∑ a, ∑ i, P i a :=
    sum_le_sum_of_subset_of_nonneg (subset_univ E) fun a _ _ => sum_nonneg fun i _ => hP i a
  have hNE : ((Fintype.card N : ℕ) : ℝ) ≤ #E := by exact_mod_cast hE
  have hN : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
  nlinarith

end Proofs

/-- **The simultaneous eating algorithm with quotas ends by step $|N|$, and the probabilistic serial
mechanism assigns random assignments.** Let $N$ be a finite set of agents and $A$ a finite set of
object types, where each type $a$ has a supply $q_a \ge 1$ of identical copies, an integer, with
$\sum_a q_a \ge |N|$, and let each agent $i$ have a strict preference $\succ_i$ over $A$, forming
the profile $\succ$. The simultaneous eating algorithm starts from the state $(0, 0)$, at time $0$
with nothing eaten. At a state $(t, P)$ of a time $t$ and the amounts $P_{i,a}$ of each type $a$
that each agent $i$ has eaten, let $R$ be the set of the types not yet exhausted, those with
$\sum_i P_{i,a} < q_a$; agent $i$ eats from his favorite type in $R$, the type $a \in R$ with
$a \succ_i b$ for every other $b \in R$, and $n_a$ is the number of agents who eat from $a$. A step
lets every agent eat at unit speed for the time
$\Delta = \min(\{1 - t\} \cup \{(q_a - \sum_i P_{i,a}) / n_a : a \in R,\ n_a > 0\})$ and leads to
the state $(t + \Delta, P')$, with $P'_{i,a} = P_{i,a} + \Delta$ if agent $i$ eats from $a$ and
$P'_{i,a} = P_{i,a}$ otherwise. Let $(\tau_k, P^{(k)})$ be the state after $k$ steps, and let
$\mathrm{PS}_{i,a}(\succ) = P^{(|N|)}_{i,a}$ be the amount of type $a$ that agent $i$ has eaten
after $|N|$ steps. Then:

1. if there is at least one agent, $\tau_{|N|} = 1$: the algorithm reaches time $1$ within $|N|$
   steps, and $(\tau_k, P^{(k)}) = (\tau_{|N|}, P^{(|N|)})$ for every $k \ge |N|$;
2. every agent has eaten exactly one unit, $\sum_a \mathrm{PS}_{i,a}(\succ) = 1$ for every agent
   $i$;
3. $\mathrm{PS}(\succ)$ is a random assignment: $0 \le \mathrm{PS}_{i,a}(\succ) \le 1$ for every
   agent $i$ and type $a$, $\sum_i \mathrm{PS}_{i,a}(\succ) \le q_a$ for every type $a$, and
   $\sum_a \mathrm{PS}_{i,a}(\succ) = 1$ for every agent $i$.

Source: derived here, for the simultaneous eating algorithm of T. Hashimoto, D. Hirata, O. Kesten,
M. Kurino and M. U. Ünver, "Two axiomatic approaches to the probabilistic serial mechanism",
Theoretical Economics 9 (2014), 253–277 (the version read: the published open-access version),
Section 4, p. 260, which states that the algorithm stops within $|N|$ steps, at time $1$, with
every agent having eaten one unit in all, for agents with strict preferences and supplies of at
least one copy of each type and of at least $|N|$ copies in all. -/
theorem eatingState_card_and_isMechanism_probabilisticSerial (S : Supply N A) :
    (∀ pr, Nonempty N → (eatingState S pr (Fintype.card N)).1 = 1 ∧
      ∀ k, Fintype.card N ≤ k → eatingState S pr k = eatingState S pr (Fintype.card N)) ∧
    (∀ pr i, ∑ a, probabilisticSerial S pr i a = 1) ∧
    IsMechanism S (probabilisticSerial S) := by
  have hrow : ∀ pr i, ∑ a, probabilisticSerial S pr i a = 1 := fun pr i => by
    have : Nonempty N := ⟨i⟩
    rw [probabilisticSerial, (inv_eatingState (S := S) (pr := pr) _).2.2.2.2 i,
      fst_eatingState_card]
  refine ⟨fun pr hN => ⟨fst_eatingState_card, fun k hk => ?_⟩, hrow, fun pr => ?_⟩
  · induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [eatingState_succ, ih]
      exact eatingStep_of_eq_one (inv_eatingState _) fst_eatingState_card
  · obtain ⟨-, -, hP, hcol, -⟩ := inv_eatingState (S := S) (pr := pr) (Fintype.card N)
    refine ⟨fun i a => ⟨hP i a, ?_⟩, hcol, hrow pr⟩
    calc probabilisticSerial S pr i a ≤ ∑ b, probabilisticSerial S pr i b :=
          single_le_sum (fun b _ => hP i b) (mem_univ a)
      _ = 1 := hrow pr i

end MathlibExt.GameTheory.Matching.ProbabilisticSerial
