/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.MetricDistortion
public import MathlibExt.GameTheory.SocialChoice.CondorcetCycle
public import Mathlib.Analysis.Real.Sqrt
import MathlibExt.GameTheory.SocialChoice.Black
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weighted uncovered sets and metric distortion $2 + \sqrt 5$

For finitely many voters $V$ ($n$ of them), finitely many candidates $C$ and a ranking profile
$\sigma$, write $|ab|$ for the number of voters ranking $a$ above $b$. For $\lambda \in [1/2, 1]$,
the $\lambda$-weighted uncovered set of Munagala and Wang consists of the candidates $a$ such that
for every other candidate $b$, either $|ab| \ge (1 - \lambda) n$, or some candidate
$c \notin \{a, b\}$ has $|ac| \ge (1 - \lambda) n$ and $|cb| \ge \lambda n$. It is nonempty, and
every candidate $a$ of the $\varphi$-weighted uncovered set, for $\varphi = (\sqrt 5 - 1)/2$, has
social cost at most $2 + \sqrt 5$ times that of every candidate under every pseudometric consistent
with the profile. A rule selecting such a candidate has metric distortion at most $2 + \sqrt 5$,
and no $\lambda \in [1/2, 1]$ guarantees less for every rule selecting from its weighted uncovered
set.

## Main definitions

* `weightedUncoveredSet`: the $\lambda$-weighted uncovered set of a profile.

## Main results

* `weightedUncoveredSet_nonempty_and_distortion_le`: the weighted uncovered sets are nonempty,
  rules selecting from the $\varphi$-weighted one have metric distortion at most $2 + \sqrt 5$,
  and the bound is tight for the family of these rules.

## Implementation notes

* The counts $|ab|$ are main's `CondorcetCycle.supporters`, and the distortion is main's
  `distortion`, with its pseudometrics on `V ⊕ C` and its convention for a least social cost of
  $0$.
* Nonemptiness follows Munagala and Wang's cycle argument. If every candidate $a$ had a candidate
  $f(a) \ne a$ violating both conditions, a periodic point $y$ of $f$ (with minimal period $p$)
  would give a cycle of distinct candidates $y_0, \dots, y_{p-1}$. The count $|y_0 y_m|$ is below
  $(1 - \lambda) n \le \lambda n$ at $m = 1$ and above $\lambda n$ at $m = p - 1$; at the first $m$
  where it exceeds $\lambda n$, the candidate $y_0$ would satisfy the second condition for the
  pair $(y_{m-1}, y_m)$.
* The bound follows Munagala and Wang's Lemmas 3.5 and 3.7, with their use of Anshelevich,
  Bhardwaj, Elkind, Postl and Skowron's Lemma 14 written out voter by voter.
* Tightness follows Munagala and Wang's Theorem 3.10, with points of the plane under the sup
  distance (`exists_lt_distortion_of_mem_Icc`). For $\lambda \ge \varphi$, voters ranking
  $a \succ b \succ c$ sit halfway between $a$ and $b$ and the others at $b$, with $c$ far away.
  For $\lambda < \varphi$, voters ranking $b \succ a \succ c$ sit at $b$ and voters ranking
  $c \succ b \succ a$ between $b$ and $c$; the source's exact proportions need a rational $\lambda$,
  and one extra voter at distance $2$ from every candidate, ranking $a \succ c \succ b$, makes $a$
  a member of the weighted uncovered set for every $\lambda$, as the source's footnote suggests.
* Running time is not stated here; the version of the source read claims no running time for this
  rule.

## References

* K. Munagala and K. Wang, *Improved metric distortion for deterministic social choice rules*,
  EC 2019, arXiv:1905.01401v1 (the version read): Section 2.2 (pp. 3–4), Definition 3.1 (p. 5),
  Lemma 3.2 (p. 6), Theorem 3.4 (p. 6), Lemmas 3.5 (pp. 6–7), 3.7 and 3.8 (pp. 7–8), and
  Theorem 3.10 with Figure 3 (p. 9).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.MetricDistortion

open Finset
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (supporters)

variable {V C : Type*}

/-- **Weighted uncovered set.** Let $V$ be a finite set of $n$ voters, $C$ a set of candidates and
$\sigma$ a ranking profile, giving each voter $v$ a strict total ranking $\succ_v$ of $C$, and
write $|ab|$ for the number of voters $v$ with $a \succ_v b$. For a real number $\lambda$, the
$\lambda$-weighted uncovered set is the set of candidates $a$ such that for every candidate
$b \ne a$, either $|ab| \ge (1 - \lambda) n$, or there is a candidate $c \notin \{a, b\}$ with
$|ac| \ge (1 - \lambda) n$ and $|cb| \ge \lambda n$.

Source: introduced here, for the $\lambda$-weighted uncovered set of K. Munagala and K. Wang,
*Improved metric distortion for deterministic social choice rules*, EC 2019, arXiv:1905.01401v1
(the version read): Definition 3.1 (p. 5), which is stated there for $\lambda \in [1/2, 1]$,
finitely many candidates and $n$ voters; for $\lambda < 1/2$ its Definition 3.9 (p. 9) defines the
set differently, with first condition $|ab| \ge \lambda n$. -/
def weightedUncoveredSet [Fintype V] (σ : Profile C V) (t : ℝ) : Set C :=
  {a | ∀ b, b ≠ a → (1 - t) * Fintype.card V ≤ (supporters σ a b).card ∨
    ∃ c, c ≠ a ∧ c ≠ b ∧ (1 - t) * Fintype.card V ≤ (supporters σ a c).card ∧
      t * Fintype.card V ≤ (supporters σ c b).card}

/-! ### Counting voters -/

-- For distinct candidates, every voter ranks one of them above the other, and not both.
theorem card_supporters_add_card_supporters [Fintype V] (σ : Profile C V) {a b : C}
    (hab : a ≠ b) :
    (supporters σ a b).card + (supporters σ b a).card = Fintype.card V := by
  classical
  rw [← Finset.card_union_of_disjoint, ← Finset.card_univ]
  · congr 1
    ext v
    simp only [Finset.mem_union, mem_supporters, Finset.mem_univ, iff_true]
    exact (σ v).total hab
  · rw [Finset.disjoint_left]
    intro v h1 h2
    rw [mem_supporters] at h1 h2
    exact (σ v).irrefl a ((σ v).trans h1 h2)

/-! ### Nonemptiness -/

-- Distinct candidates `a ≠ b` whose second condition fails for every `c`: the violation that
-- keeps `a` out of the weighted uncovered set.
private def Violates [Fintype V] (σ : Profile C V) (t : ℝ) (a b : C) : Prop :=
  b ≠ a ∧ (supporters σ a b).card < (1 - t) * Fintype.card V ∧
    ∀ c, c ≠ a → c ≠ b → (supporters σ a c).card < (1 - t) * Fintype.card V ∨
      (supporters σ c b).card < t * Fintype.card V

private theorem exists_violates_of_not_mem [Fintype V] {σ : Profile C V} {t : ℝ} {a : C}
    (h : a ∉ weightedUncoveredSet σ t) : ∃ b, Violates σ t a b := by
  simp only [weightedUncoveredSet, Set.mem_ofPred_eq, not_forall, not_or, not_exists,
    not_and, not_le] at h
  obtain ⟨b, hba, h1, h2⟩ := h
  refine ⟨b, hba, h1, fun c hca hcb => ?_⟩
  by_contra hc
  push Not at hc
  exact absurd (h2 c hca hcb hc.1) (not_lt.2 hc.2)

-- The weighted uncovered set is nonempty for `1/2 ≤ λ ≤ 1`.
theorem weightedUncoveredSet_nonempty [Fintype V] [Finite C] [Nonempty C] (σ : Profile C V)
    {t : ℝ} (ht : 1 / 2 ≤ t) : (weightedUncoveredSet σ t).Nonempty := by
  classical
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hall : ∀ a, ∃ b, Violates σ t a b := fun a =>
    exists_violates_of_not_mem (hne ▸ Set.notMem_empty a)
  choose f hf using hall
  set n : ℝ := (Fintype.card V : ℝ) with hn
  -- A periodic point of `f` and its minimal period.
  obtain ⟨i, j, hij, hfij⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ =>
    f^[k] (Classical.arbitrary C)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hfij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  set y := f^[i] (Classical.arbitrary C) with hy
  have hper : Function.IsPeriodicPt f (j - i) y := by
    change f^[j - i] (f^[i] _) = f^[i] _
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact hfij.symm
  set p := Function.minimalPeriod f y with hp
  have hp0 : 0 < p := hper.minimalPeriod_pos (Nat.sub_pos_of_lt hlt)
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := y)
  have hsucc : ∀ m, f (f^[m] y) = f^[m + 1] y := fun m =>
    (Function.iterate_succ_apply' f m y).symm
  have hpp : f^[p] y = y := Function.iterate_minimalPeriod
  -- The iterates below the period are distinct from `y`.
  have hne0 : ∀ m, 0 < m → m < p → f^[m] y ≠ y := fun m hm hmp h =>
    (Nat.pos_iff_ne_zero.1 hm) (hinj (Set.mem_Iio.2 hmp) (Set.mem_Iio.2 hp0) (by simpa using h))
  -- `g m = |y y_m|`.
  set g : ℕ → ℝ := fun m => ((supporters σ y (f^[m] y)).card : ℝ) with hg
  have hcount : ∀ m, 0 < m → m < p →
      (supporters σ (f^[m] y) y).card = n - g m := fun m hm hmp => by
    have := card_supporters_add_card_supporters σ (hne0 m hm hmp).symm
    simp only [hg, hn]
    rw [← this]
    push_cast
    ring
  -- The period is at least `2`, since `f a ≠ a`.
  have hp1 : p ≠ 1 := fun h => (hf y).1 (by simpa [h] using hpp)
  have hp2 : 2 ≤ p := by omega
  -- At `m = 1`: `|y y_1| < (1 - λ) n ≤ λ n`.
  have hg1 : g 1 < t * n := by
    have := (hf y).2.1
    have h1 : (1 - t) * n ≤ t * n := by
      have : 0 ≤ n := Nat.cast_nonneg _
      nlinarith
    simp only [hg, Function.iterate_one]
    linarith
  -- At `m = p - 1`: `|y y_{p-1}| > λ n`.
  have hgp : t * n < g (p - 1) := by
    have hv := (hf (f^[p - 1] y)).2.1
    rw [hsucc, Nat.sub_add_cancel (by omega : 1 ≤ p), hpp] at hv
    rw [hcount (p - 1) (by omega) (by omega)] at hv
    linarith
  -- The first index where the count exceeds `λ n`.
  have hex : ∃ m, 1 ≤ m ∧ t * n < g m := ⟨p - 1, by omega, hgp⟩
  obtain ⟨hm1, hgm⟩ : 1 ≤ Nat.find hex ∧ t * n < g (Nat.find hex) := Nat.find_spec hex
  have hmp : Nat.find hex ≤ p - 1 := Nat.find_min' hex ⟨by omega, hgp⟩
  have hmin : ∀ k, k < Nat.find hex → ¬ (1 ≤ k ∧ t * n < g k) := fun k hk => Nat.find_min hex hk
  set m := Nat.find hex with hm
  have hm2 : 2 ≤ m := by
    by_contra h
    have : m = 1 := by omega
    rw [this] at hgm
    linarith
  have hgm' : g (m - 1) ≤ t * n := by
    have := hmin (m - 1) (by omega)
    push Not at this
    exact this (by omega)
  -- `y` satisfies the second condition for the pair `(y_{m-1}, y_m)`.
  have hv := (hf (f^[m - 1] y)).2.2 y (hne0 (m - 1) (by omega) (by omega)).symm
  rw [hsucc, Nat.sub_add_cancel (by omega : 1 ≤ m)] at hv
  rcases hv (hne0 m (by omega) (by omega)).symm with h | h
  · rw [hcount (m - 1) (by omega) (by omega)] at h
    linarith
  · exact absurd hgm (not_lt.2 (by simpa [hg] using h.le))

/-! ### Social costs -/

section Costs

variable {σ : Profile C V} {d : PseudoMetric (V ⊕ C) ℝ}

-- Under a consistent pseudometric, a voter is at least as close to a candidate it ranks higher.
theorem dist_le_dist_of_lt (hd : IsConsistent σ d) {v : V} {a b : C} (h : (σ v).lt a b) :
    d (.inl v) (.inr a) ≤ d (.inl v) (.inr b) := by
  by_contra h'
  exact (σ v).irrefl a ((σ v).trans h (hd v b a (not_le.1 h')))

-- If `v` ranks `a` above `b`, then `d(a, b) ≤ 2 d(v, b)`.
private theorem dist_le_two_mul (hd : IsConsistent σ d) {v : V} {a b : C} (h : (σ v).lt a b) :
    d (.inr a) (.inr b) ≤ 2 * d (.inl v) (.inr b) := by
  have h1 := d.triangle (.inr a) (.inl v) (.inr b)
  rw [d.symm (.inr a) (.inl v)] at h1
  linarith [dist_le_dist_of_lt hd h]

-- `d(v, a) ≤ d(v, b) + d(a, b)`.
private theorem dist_le_dist_add (v : V) (a b : C) :
    d (.inl v) (.inr a) ≤ d (.inl v) (.inr b) + d (.inr a) (.inr b) := by
  have := d.triangle (.inl v) (.inr b) (.inr a)
  rw [d.symm (.inr b) (.inr a)] at this
  exact this

-- A sum of a constant over a set of voters.
private theorem sum_ite_mem_const [Fintype V] [DecidableEq V] (S : Finset V) (x : ℝ) :
    ∑ v, (if v ∈ S then x else 0) = S.card * x := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

-- `√5` squared.
private theorem sqrt_five_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

-- One step: if `|ab| ≥ (1 - φ) n`, then `SC(a) ≤ (2 + √5) SC(b)` (Munagala–Wang, Lemma 3.5).
private theorem socialCost_le_of_card_supporters [Fintype V] (hd : IsConsistent σ d) {a b : C}
    (hab : a ≠ b) (h : (1 - (√5 - 1) / 2) * Fintype.card V ≤ (supporters σ a b).card) :
    socialCost d a ≤ (2 + √5) * socialCost d b := by
  classical
  set D := d (.inr a) (.inr b) with hD
  have hD0 : 0 ≤ D := d.nonneg _ _
  have hcard := card_supporters_add_card_supporters σ hab
  -- `SC(a) ≤ SC(b) + |ba| D`.
  have h1 : socialCost d a ≤ socialCost d b + (supporters σ b a).card * D := by
    rw [← sum_ite_mem_const, socialCost, socialCost, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : v ∈ supporters σ b a
    · simp only [hv, ↓reduceIte]
      exact dist_le_dist_add v a b
    · simp only [hv, ↓reduceIte, add_zero]
      rcases (σ v).total hab with h' | h'
      · exact dist_le_dist_of_lt hd h'
      · exact absurd ((mem_supporters σ b a v).2 h') hv
  -- `2 SC(b) ≥ |ab| D`.
  have h2 : (supporters σ a b).card * D ≤ 2 * socialCost d b := by
    rw [← sum_ite_mem_const, socialCost, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : v ∈ supporters σ a b
    · simp only [hv, ↓reduceIte]
      exact dist_le_two_mul hd ((mem_supporters σ a b v).1 hv)
    · simp only [hv, ↓reduceIte]
      exact mul_nonneg zero_le_two (d.nonneg _ _)
  have hr := sqrt_five_sq
  have hr0 := Real.sqrt_nonneg 5
  set s : ℝ := ((supporters σ a b).card : ℝ)
  set u : ℝ := ((supporters σ b a).card : ℝ)
  set n : ℝ := (Fintype.card V : ℝ)
  have hsu : s + u = n := by simp only [s, u, n]; exact_mod_cast hcard
  -- `2 n ≤ (3 + √5) s`, hence `u ≤ (1 + √5) s / 2`.
  have h3 : 2 * n ≤ (3 + √5) * s := by
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 3 + √5)
    have h5 : √5 ^ 2 * n = 5 * n := by rw [hr]
    nlinarith [hmul, h5]
  have h4 : u * D ≤ (1 + √5) / 2 * s * D := mul_le_mul_of_nonneg_right (by linarith) hD0
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (1 + √5) / 2)
  have h6 : (1 + √5) / 2 * (2 * socialCost d b) = (1 + √5) * socialCost d b := by ring
  linarith

-- Two steps: if `|ac| ≥ (1 - φ) n` and `|cb| ≥ φ n`, then `SC(a) ≤ (2 + √5) SC(b)`
-- (Munagala–Wang, Lemma 3.7).
private theorem socialCost_le_of_card_supporters_two [Fintype V] (hd : IsConsistent σ d)
    {a b c : C} (hab : a ≠ b) (hca : c ≠ a)
    (hac : (1 - (√5 - 1) / 2) * Fintype.card V ≤ (supporters σ a c).card)
    (hcb' : (√5 - 1) / 2 * Fintype.card V ≤ (supporters σ c b).card) :
    socialCost d a ≤ (2 + √5) * socialCost d b := by
  classical
  set D := d (.inr a) (.inr b) with hD
  set E := d (.inr b) (.inr c) with hE
  have hD0 : 0 ≤ D := d.nonneg _ _
  have hE0 : 0 ≤ E := d.nonneg _ _
  have hr := sqrt_five_sq
  have hr0 := Real.sqrt_nonneg 5
  have hr2 : 2 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hSCb : 0 ≤ socialCost d b := Finset.sum_nonneg fun v _ => d.nonneg _ _
  by_cases hcase : D ≤ E
  · -- Case 1: `SC(b) ≥ |cb| E / 2 ≥ φ n D / 2`, and `SC(a) ≤ SC(b) + n D`.
    have h1 : socialCost d a ≤ socialCost d b + n * D := by
      rw [socialCost, socialCost, hn, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => dist_le_dist_add v a b
    have h2 : (supporters σ c b).card * E ≤ 2 * socialCost d b := by
      rw [← sum_ite_mem_const, socialCost, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hv : v ∈ supporters σ c b
      · simp only [hv, ↓reduceIte]
        rw [hE, d.symm (.inr b) (.inr c)]
        exact dist_le_two_mul hd ((mem_supporters σ c b v).1 hv)
      · simp only [hv, ↓reduceIte]
        exact mul_nonneg zero_le_two (d.nonneg _ _)
    have h3 : (√5 - 1) / 2 * n * D ≤ 2 * socialCost d b := by
      have : (√5 - 1) / 2 * n * D ≤ (supporters σ c b).card * E :=
        mul_le_mul hcb' hcase hD0 (Nat.cast_nonneg _)
      linarith
    -- `n D ≤ (1 + √5) SC(b)`, since `2 / φ = 1 + √5`.
    have h4 : n * D ≤ (1 + √5) * socialCost d b := by
      have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 1 + √5)
      have h5 : (1 + √5) * ((√5 - 1) / 2 * n * D) = (√5 ^ 2 - 1) / 2 * (n * D) := by ring
      rw [h5, hr] at hmul
      linarith
    linarith
  · -- Case 2: `E < D`. Split the voters by their rankings of `a`, `b` and `c`.
    push Not at hcase
    set P := supporters σ a b with hP
    set Q := Finset.univ.filter fun v => (σ v).lt b a ∧ (σ v).lt a c with hQ
    set R := Finset.univ.filter fun v => (σ v).lt c b ∧ (σ v).lt b a with hR
    set N := Finset.univ.filter fun v => (σ v).lt b a ∧ (σ v).lt c a with hN
    -- `SC(a) ≤ SC(b) + |N| D + |Q| E`.
    have h1 : socialCost d a ≤ socialCost d b + N.card * D + Q.card * E := by
      rw [← sum_ite_mem_const, ← sum_ite_mem_const, socialCost, socialCost,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rcases (σ v).total hab with hvab | hvba
      · have hvN : v ∉ N := fun h => (σ v).irrefl a ((σ v).trans hvab
          (Finset.mem_filter.1 h).2.1)
        have hvQ : v ∉ Q := fun h => (σ v).irrefl a ((σ v).trans hvab
          (Finset.mem_filter.1 h).2.1)
        simp only [hvN, hvQ, ↓reduceIte, add_zero]
        exact dist_le_dist_of_lt hd hvab
      · rcases (σ v).total hca.symm with hvac | hvca
        · have hvN : v ∉ N := fun h => (σ v).irrefl a ((σ v).trans hvac
            (Finset.mem_filter.1 h).2.2)
          have hvQ : v ∈ Q := Finset.mem_filter.2 ⟨Finset.mem_univ v, hvba, hvac⟩
          simp only [hvN, hvQ, ↓reduceIte, add_zero]
          -- `d(v, a) ≤ d(v, c) ≤ d(v, b) + E`.
          have := dist_le_dist_add (d := d) v c b
          rw [d.symm (.inr c) (.inr b)] at this
          linarith [dist_le_dist_of_lt hd hvac]
        · have hvN : v ∈ N := Finset.mem_filter.2 ⟨Finset.mem_univ v, hvba, hvca⟩
          have hvQ : v ∉ Q := fun h => (σ v).irrefl a ((σ v).trans (Finset.mem_filter.1 h).2.2
            hvca)
          simp only [hvN, hvQ, ↓reduceIte, add_zero]
          exact dist_le_dist_add v a b
    -- `2 SC(b) ≥ |P| D + |Q| (D - E) + |R| E`.
    have h2 : P.card * D + Q.card * (D - E) + R.card * E ≤ 2 * socialCost d b := by
      rw [← sum_ite_mem_const, ← sum_ite_mem_const, ← sum_ite_mem_const, socialCost,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      have hvb := d.nonneg (.inl v) (.inr b)
      by_cases hvP : v ∈ P
      · have hvab := (mem_supporters σ a b v).1 hvP
        have hvQ : v ∉ Q := fun h => (σ v).irrefl a ((σ v).trans hvab
          (Finset.mem_filter.1 h).2.1)
        have hvR : v ∉ R := fun h => (σ v).irrefl a ((σ v).trans hvab
          (Finset.mem_filter.1 h).2.2)
        simp only [hvP, hvQ, hvR, ↓reduceIte, add_zero]
        exact dist_le_two_mul hd hvab
      · simp only [hvP, ↓reduceIte, zero_add]
        by_cases hvQ : v ∈ Q
        · obtain ⟨-, hvba, hvac⟩ := Finset.mem_filter.1 hvQ
          have hvR : v ∉ R := fun h => (σ v).irrefl a ((σ v).trans hvac
            ((σ v).trans (Finset.mem_filter.1 h).2.1 hvba))
          simp only [hvQ, hvR, ↓reduceIte, add_zero]
          -- `D ≤ d(v, a) + d(v, b) ≤ d(v, c) + d(v, b) ≤ 2 d(v, b) + E`.
          have h5 := d.triangle (.inr a) (.inl v) (.inr b)
          rw [d.symm (.inr a) (.inl v)] at h5
          have h6 := dist_le_dist_add (d := d) v c b
          rw [d.symm (.inr c) (.inr b)] at h6
          linarith [dist_le_dist_of_lt hd hvac]
        · simp only [hvQ, ↓reduceIte, zero_add]
          by_cases hvR : v ∈ R
          · simp only [hvR, ↓reduceIte]
            rw [hE, d.symm (.inr b) (.inr c)]
            exact dist_le_two_mul hd (Finset.mem_filter.1 hvR).2.1
          · simp only [hvR, ↓reduceIte]
            linarith
    -- Counting: `|ac| ≤ |P| + |Q|`, `|cb| ≤ |P| + |R|`, `|N| ≤ |ca|` and `|P| + |Q| + |N| = n`.
    have hc1 : (supporters σ a c).card ≤ P.card + Q.card := by
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card fun v hv => ?_
        have hvac := (mem_supporters σ a c v).1 hv
        rcases (σ v).total hab with hvab | hvba
        · exact Finset.mem_union_left _ ((mem_supporters σ a b v).2 hvab)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ v, hvba, hvac⟩)
      · rw [Finset.disjoint_left]
        intro v h1 h2
        exact (σ v).irrefl a ((σ v).trans ((mem_supporters σ a b v).1 h1)
          (Finset.mem_filter.1 h2).2.1)
    have hc2 : (supporters σ c b).card ≤ P.card + R.card := by
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card fun v hv => ?_
        have hvcb := (mem_supporters σ c b v).1 hv
        rcases (σ v).total hab with hvab | hvba
        · exact Finset.mem_union_left _ ((mem_supporters σ a b v).2 hvab)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ v, hvcb, hvba⟩)
      · rw [Finset.disjoint_left]
        intro v h1 h2
        exact (σ v).irrefl a ((σ v).trans ((mem_supporters σ a b v).1 h1)
          (Finset.mem_filter.1 h2).2.2)
    have hc3 : N.card ≤ (supporters σ c a).card :=
      Finset.card_le_card fun v hv => (mem_supporters σ c a v).2 (Finset.mem_filter.1 hv).2.2
    have hc4 : (supporters σ a c).card + (supporters σ c a).card = Fintype.card V :=
      card_supporters_add_card_supporters σ hca.symm
    have hc5 : P.card + Q.card + N.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint, ← Finset.card_univ]
      · congr 1
        ext v
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        rcases (σ v).total hab with hvab | hvba
        · exact Or.inl (Or.inl ((mem_supporters σ a b v).2 hvab))
        · rcases (σ v).total hca.symm with hvac | hvca
          · exact Or.inl (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ v, hvba, hvac⟩))
          · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ v, hvba, hvca⟩)
      · rw [Finset.disjoint_left]
        intro v h1 h2
        rcases Finset.mem_union.1 h1 with h1 | h1
        · exact (σ v).irrefl a ((σ v).trans ((mem_supporters σ a b v).1 h1)
            (Finset.mem_filter.1 h2).2.1)
        · exact (σ v).irrefl a ((σ v).trans (Finset.mem_filter.1 h1).2.2
            (Finset.mem_filter.1 h2).2.2)
      · rw [Finset.disjoint_left]
        intro v h1 h2
        exact (σ v).irrefl a ((σ v).trans ((mem_supporters σ a b v).1 h1)
          (Finset.mem_filter.1 h2).2.1)
    -- The arithmetic, with `p, q, ρ, ν` the four counts.
    have hc1r : ((supporters σ a c).card : ℝ) ≤ (P.card : ℝ) + Q.card := by exact_mod_cast hc1
    have hc2r : ((supporters σ c b).card : ℝ) ≤ (P.card : ℝ) + R.card := by exact_mod_cast hc2
    have hc3r : (N.card : ℝ) ≤ (supporters σ c a).card := by exact_mod_cast hc3
    have hc4r : ((supporters σ a c).card : ℝ) + (supporters σ c a).card = n := by
      rw [hn]; exact_mod_cast hc4
    have hc5r : (P.card : ℝ) + Q.card + N.card = n := by rw [hn]; exact_mod_cast hc5
    set p : ℝ := (P.card : ℝ)
    set q : ℝ := (Q.card : ℝ)
    set ρ : ℝ := (R.card : ℝ)
    set ν : ℝ := (N.card : ℝ)
    have hc1' : (1 - (√5 - 1) / 2) * n ≤ p + q := by linarith
    have hc2' : (√5 - 1) / 2 * n ≤ p + ρ := by linarith
    have hc5' : p + q + ν = n := hc5r
    have hc3' : ν ≤ n - ((supporters σ a c).card : ℝ) := by linarith
    have hq0 : 0 ≤ q := Nat.cast_nonneg _
    have hν0 : 0 ≤ ν := Nat.cast_nonneg _
    have hρ0 : 0 ≤ ρ := Nat.cast_nonneg _
    have hp0 : 0 ≤ p := Nat.cast_nonneg _
    -- `2 SC(b) ≥ (1 - φ) n (D - E) + φ n E`.
    have h3 : (1 - (√5 - 1) / 2) * n * (D - E) + (√5 - 1) / 2 * n * E ≤ 2 * socialCost d b := by
      have hDE : 0 ≤ D - E := by linarith
      have : p * D + q * (D - E) + ρ * E = (p + q) * (D - E) + (p + ρ) * E := by ring
      have h7 : (1 - (√5 - 1) / 2) * n * (D - E) ≤ (p + q) * (D - E) :=
        mul_le_mul_of_nonneg_right hc1' hDE
      have h8 : (√5 - 1) / 2 * n * E ≤ (p + ρ) * E := mul_le_mul_of_nonneg_right hc2' hE0
      linarith
    -- `φ (ν D + q E) ≤ 2 SC(b)`, using `1 - φ = φ²`, `ν ≤ φ n` and `ν + q ≤ n`.
    have hφ : (1 - (√5 - 1) / 2) = ((√5 - 1) / 2) ^ 2 := by
      rw [div_pow, sub_sq, hr]
      ring
    have hν : ν ≤ (√5 - 1) / 2 * n := by
      have : ((supporters σ a c).card : ℝ) ≥ (1 - (√5 - 1) / 2) * n := hac
      linarith
    have hνq : ν + q ≤ n := by linarith
    have h9 : (√5 - 1) / 2 * (ν * D + q * E) ≤ 2 * socialCost d b := by
      have hφ0 : 0 ≤ (√5 - 1) / 2 := by linarith
      have hDE : 0 ≤ D - E := by linarith
      -- `φ ν (D - E) ≤ (1 - φ) n (D - E)` and `φ (ν + q) E ≤ φ n E`.
      have h10 : (√5 - 1) / 2 * ν * (D - E) ≤ (1 - (√5 - 1) / 2) * n * (D - E) := by
        rw [hφ]
        apply mul_le_mul_of_nonneg_right _ hDE
        calc (√5 - 1) / 2 * ν ≤ (√5 - 1) / 2 * ((√5 - 1) / 2 * n) :=
              mul_le_mul_of_nonneg_left hν hφ0
          _ = ((√5 - 1) / 2) ^ 2 * n := by ring
      have h11 : (√5 - 1) / 2 * (ν + q) * E ≤ (√5 - 1) / 2 * n * E := by
        apply mul_le_mul_of_nonneg_right _ hE0
        exact mul_le_mul_of_nonneg_left hνq hφ0
      have h13 : (√5 - 1) / 2 * (ν * D + q * E) =
          (√5 - 1) / 2 * ν * (D - E) + (√5 - 1) / 2 * (ν + q) * E := by ring
      linarith
    -- `2 / φ = 1 + √5`.
    have h12 : ν * D + q * E ≤ (1 + √5) * socialCost d b := by
      have hmul := mul_le_mul_of_nonneg_left h9 (by positivity : (0 : ℝ) ≤ 1 + √5)
      have h14 : (1 + √5) * ((√5 - 1) / 2 * (ν * D + q * E)) =
          (√5 ^ 2 - 1) / 2 * (ν * D + q * E) := by ring
      rw [h14, hr] at hmul
      linarith
    linarith

-- A candidate of the `φ`-weighted uncovered set has social cost at most `2 + √5` times that of
-- every candidate.
theorem socialCost_le_of_mem_weightedUncoveredSet [Fintype V] (hd : IsConsistent σ d) {a : C}
    (ha : a ∈ weightedUncoveredSet σ ((√5 - 1) / 2)) (b : C) :
    socialCost d a ≤ (2 + √5) * socialCost d b := by
  by_cases hab : b = a
  · subst hab
    have h0 : 0 ≤ socialCost d b := Finset.sum_nonneg fun v _ => d.nonneg _ _
    exact le_mul_of_one_le_left h0 (by linarith [Real.sqrt_nonneg 5])
  · rcases ha b hab with h | ⟨c, hca, -, h1, h2⟩
    · exact socialCost_le_of_card_supporters hd (Ne.symm hab) h
    · exact socialCost_le_of_card_supporters_two hd (Ne.symm hab) hca h1 h2

end Costs

/-! ### Distortion -/

-- A rule selecting from the `φ`-weighted uncovered set has distortion at most `2 + √5`.
theorem distortion_le_of_forall_mem_weightedUncoveredSet [Fintype V] [Finite C] [Nonempty C]
    {f : Profile C V → C} (hf : ∀ σ, f σ ∈ weightedUncoveredSet σ ((√5 - 1) / 2)) :
    distortion f ≤ ENNReal.ofReal (2 + √5) := by
  have := Fintype.ofFinite C
  refine iSup₂_le fun σ d => iSup_le fun hd => ?_
  obtain ⟨b, -, hb⟩ := Finset.exists_min_image Finset.univ (fun c => socialCost d c)
    Finset.univ_nonempty
  have hinf : (⨅ c, ENNReal.ofReal (socialCost d c)) = ENNReal.ofReal (socialCost d b) :=
    le_antisymm (iInf_le _ b) (le_iInf fun c =>
      ENNReal.ofReal_le_ofReal (hb c (Finset.mem_univ c)))
  rw [hinf]
  have hle := socialCost_le_of_mem_weightedUncoveredSet hd (hf σ) b
  have h0 : 0 ≤ socialCost d b := Finset.sum_nonneg fun v _ => d.nonneg _ _
  have hr : (1 : ℝ) ≤ 2 + √5 := by linarith [Real.sqrt_nonneg 5]
  unfold costRatio
  split_ifs with h
  · exact ENNReal.one_le_ofReal.2 hr
  · by_cases hb0 : socialCost d b = 0
    · -- Then `SC(f σ) = 0` too, and the ratio is `1`.
      have : socialCost d (f σ) ≤ 0 := by rw [hb0, mul_zero] at hle; exact hle
      exact absurd ⟨ENNReal.ofReal_eq_zero.2 this, ENNReal.ofReal_eq_zero.2 hb0.le⟩ h
    · have hpos : 0 < socialCost d b := lt_of_le_of_ne h0 (Ne.symm hb0)
      rw [ENNReal.div_le_iff (by simpa using hpos) ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal hle

/-! ### Tightness -/

section Tight

-- The strict total order of three candidates ranked by an injective rank, lower ranks first.
private def byRank (r : Fin 3 → ℕ) (hr : Function.Injective r) :
    MathlibExt.Order.StrictTotalOrder (Fin 3) :=
  MathlibExt.Order.StrictTotalOrder.mk (fun x y => r x < r y) (fun x => lt_irrefl (r x))
    (fun h1 h2 => lt_trans h1 h2) (fun h => lt_or_gt_of_ne (hr.ne h))

-- Voters in three blocks of sizes `k`, `m` and `j`, and the block of a voter.
private def blockType {k m j : ℕ} : Fin k ⊕ Fin m ⊕ Fin j → Fin 3 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))

private theorem sum_blockType {k m j : ℕ} (g : Fin 3 → ℝ) :
    ∑ v : Fin k ⊕ Fin m ⊕ Fin j, g (blockType v) = k * g 0 + m * g 1 + j * g 2 := by
  simp only [Fintype.sum_sum_type, blockType, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

-- The pseudometric of points of the plane with the sup distance.
private def planeMetric {X : Type*} (pos : X → ℝ × ℝ) : PseudoMetric X ℝ :=
  ⟨fun x y => dist (pos x) (pos y), fun _ => dist_self _, fun _ _ => dist_comm _ _,
    fun _ _ _ => dist_triangle _ _ _⟩

-- An election with three blocks of voters: block `i` ranks by `R i` and sits at `pv i`, and
-- the candidates sit at `pc`.
private def blockProfile {k m j : ℕ} (R : Fin 3 → MathlibExt.Order.StrictTotalOrder (Fin 3)) :
    Profile (Fin 3) (Fin k ⊕ Fin m ⊕ Fin j) :=
  fun v => R (blockType v)

private def blockMetric {k m j : ℕ} (pv pc : Fin 3 → ℝ × ℝ) :
    PseudoMetric ((Fin k ⊕ Fin m ⊕ Fin j) ⊕ Fin 3) ℝ :=
  planeMetric (Sum.elim (fun v => pv (blockType v)) pc)

private theorem isConsistent_block {k m j : ℕ}
    {R : Fin 3 → MathlibExt.Order.StrictTotalOrder (Fin 3)} {pv pc : Fin 3 → ℝ × ℝ}
    (h : ∀ i x y, dist (pv i) (pc x) < dist (pv i) (pc y) → (R i).lt x y) :
    IsConsistent (blockProfile (k := k) (m := m) (j := j) R) (blockMetric pv pc) :=
  fun v x y hxy => h (blockType v) x y hxy

private theorem socialCost_block {k m j : ℕ} (pv pc : Fin 3 → ℝ × ℝ) (x : Fin 3) :
    socialCost (blockMetric (k := k) (m := m) (j := j) pv pc) x =
      k * dist (pv 0) (pc x) + m * dist (pv 1) (pc x) + j * dist (pv 2) (pc x) :=
  sum_blockType (fun i => dist (pv i) (pc x))

open Classical in
private theorem card_supporters_block {k m j : ℕ}
    (R : Fin 3 → MathlibExt.Order.StrictTotalOrder (Fin 3)) (x y : Fin 3) :
    ((supporters (blockProfile (k := k) (m := m) (j := j) R) x y).card : ℝ) =
      k * (if (R 0).lt x y then 1 else 0) + m * (if (R 1).lt x y then 1 else 0) +
        j * (if (R 2).lt x y then 1 else 0) := by
  rw [CondorcetCycle.supporters, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact sum_blockType (fun i => if (R i).lt x y then 1 else 0)

-- From one consistent election in which a candidate `a` of the weighted uncovered set has
-- social cost above `r` times another's, some rule selecting from the weighted uncovered set has
-- distortion above `r`.
private theorem exists_lt_distortion_of_election {V' : Type*} [Fintype V'] {t r : ℝ}
    (ht : 1 / 2 ≤ t) (σ₀ : Profile (Fin 3) V') (d₀ : PseudoMetric (V' ⊕ Fin 3) ℝ)
    (hd : IsConsistent σ₀ d₀) {a b : Fin 3} (ha : a ∈ weightedUncoveredSet σ₀ t)
    (hpos : 0 < socialCost d₀ a) (hr : r * socialCost d₀ b < socialCost d₀ a) :
    ∃ f : Profile (Fin 3) V' → Fin 3, (∀ σ, f σ ∈ weightedUncoveredSet σ t) ∧
      ENNReal.ofReal r < distortion f := by
  classical
  refine ⟨fun σ => if σ = σ₀ then a else (weightedUncoveredSet_nonempty σ ht).some,
    fun σ => ?_, ?_⟩
  · by_cases h : σ = σ₀
    · simp only [h, ↓reduceIte]
      exact ha
    · simp only [h, ↓reduceIte]
      exact (weightedUncoveredSet_nonempty σ ht).some_mem
  · set x := ENNReal.ofReal (socialCost d₀ a)
    set y := ⨅ c, ENNReal.ofReal (socialCost d₀ c)
    set z := ENNReal.ofReal (socialCost d₀ b)
    have hx0 : x ≠ 0 := by simpa [x] using hpos
    have hyz : y ≤ z := iInf_le _ b
    have h1 : costRatio x y ≤ distortion
        (fun σ => if σ = σ₀ then a else (weightedUncoveredSet_nonempty σ ht).some) := by
      unfold distortion
      refine le_iSup₂_of_le σ₀ d₀ (le_iSup_of_le hd ?_)
      simp only [↓reduceIte]
      exact le_rfl
    refine lt_of_lt_of_le ?_ h1
    have h2 : costRatio x y = x / y := by
      unfold costRatio
      simp only [hx0, false_and, ↓reduceIte]
    rw [h2]
    refine lt_of_lt_of_le ?_ (ENNReal.div_le_div_left hyz x)
    by_cases hb0 : socialCost d₀ b ≤ 0
    · rw [show z = 0 from ENNReal.ofReal_of_nonpos hb0, ENNReal.div_zero hx0]
      exact ENNReal.ofReal_lt_top
    · push Not at hb0
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by simpa [z] using hb0))
        (Or.inl ENNReal.ofReal_ne_top)]
      by_cases hr0 : r ≤ 0
      · rw [ENNReal.ofReal_of_nonpos hr0, zero_mul]
        exact pos_iff_ne_zero.2 hx0
      · push Not at hr0
        rw [← ENNReal.ofReal_mul hr0.le]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 hr

-- For `λ ≥ φ`: voters `a ≻ b ≻ c` halfway between `a` and `b`, voters `b ≻ a ≻ c` at `b`, and a
-- far candidate `c`.
private theorem exists_lt_distortion_of_le {t r : ℝ} (ht : (√5 - 1) / 2 ≤ t) (ht1 : t ≤ 1)
    (hr : r < 2 + √5) :
    ∃ (V' : Type) (_ : Fintype V') (f : Profile (Fin 3) V' → Fin 3),
      (∀ σ, f σ ∈ weightedUncoveredSet σ t) ∧ ENNReal.ofReal r < distortion f := by
  classical
  have hr5 := sqrt_five_sq
  have hr0 := Real.sqrt_nonneg 5
  have hr2 : 2 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr3 : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  -- `(r + 1)(1 - λ) < 2`.
  have hgap : 0 < 2 - max (r + 1) 0 * (1 - t) := by
    have h1 : max (r + 1) 0 < 3 + √5 := max_lt (by linarith) (by linarith)
    have h2 : 1 - t ≤ (3 - √5) / 2 := by linarith
    have h3 : 0 ≤ 1 - t := by linarith
    have h4 : max (r + 1) 0 * (1 - t) ≤ max (r + 1) 0 * ((3 - √5) / 2) :=
      mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
    have h5 : max (r + 1) 0 * ((3 - √5) / 2) < (3 + √5) * ((3 - √5) / 2) :=
      mul_lt_mul_of_pos_right h1 (by linarith)
    have h6 : (3 + √5) * ((3 - √5) / 2) = 2 := by nlinarith
    linarith
  have hX : 0 ≤ (max (r + 1) 0 + 1) / (2 - max (r + 1) 0 * (1 - t)) :=
    div_nonneg (by linarith [le_max_right (r + 1) 0]) hgap.le
  obtain ⟨n, hn'⟩ := exists_nat_gt ((max (r + 1) 0 + 1) / (2 - max (r + 1) 0 * (1 - t)) + 1)
  have hn : (max (r + 1) 0 + 1) / (2 - max (r + 1) 0 * (1 - t)) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have h1t : 0 ≤ (1 - t) * n := mul_nonneg (by linarith) hn0
  set k := ⌈(1 - t) * n⌉₊ with hk
  have hk1 : (1 - t) * n ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < (1 - t) * n + 1 := Nat.ceil_lt_add_one h1t
  have hkn : k ≤ n := Nat.ceil_le.2 (by nlinarith)
  set m := n - k with hm
  have hkm : (k : ℝ) + m = n := by
    rw [hm, Nat.cast_sub hkn]
    ring
  let R : Fin 3 → MathlibExt.Order.StrictTotalOrder (Fin 3) :=
    ![byRank ![0, 1, 2] (by decide), byRank ![1, 0, 2] (by decide),
      byRank ![0, 1, 2] (by decide)]
  let pv : Fin 3 → ℝ × ℝ := ![(1, 0), (2, 0), (1, 0)]
  let pc : Fin 3 → ℝ × ℝ := ![(0, 0), (2, 0), (10, 0)]
  have hcons : ∀ i x y, dist (pv i) (pc x) < dist (pv i) (pc y) → (R i).lt x y := by
    intro i x y
    fin_cases i <;> fin_cases x <;> fin_cases y <;>
      norm_num [pv, pc, R, byRank, Prod.dist_eq, Real.dist_eq]
  have hcard : (Fintype.card (Fin k ⊕ Fin m ⊕ Fin 0) : ℝ) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin, add_zero]
    push_cast
    exact hkm
  have hmem : (0 : Fin 3) ∈
      weightedUncoveredSet (blockProfile (k := k) (m := m) (j := 0) R) t := by
    intro b hb
    left
    rw [hcard, card_supporters_block]
    fin_cases b
    · exact absurd rfl hb
    · norm_num [R, byRank]
      exact hk1
    · norm_num [R, byRank]
      have : 0 ≤ t * n := mul_nonneg (by linarith) hn0
      nlinarith
  have hSCa : socialCost (blockMetric (k := k) (m := m) (j := 0) pv pc) 0 = 2 * n - k := by
    rw [socialCost_block]
    norm_num [pv, pc, Prod.dist_eq, Real.dist_eq]
    linarith
  have hSCb : socialCost (blockMetric (k := k) (m := m) (j := 0) pv pc) 1 = k := by
    rw [socialCost_block]
    norm_num [pv, pc, Prod.dist_eq, Real.dist_eq]
  refine ⟨Fin k ⊕ Fin m ⊕ Fin 0, inferInstance, ?_⟩
  refine exists_lt_distortion_of_election (b := 1) (by linarith) _ _ (isConsistent_block hcons)
    hmem (by rw [hSCa]; linarith) ?_
  rw [hSCa, hSCb]
  -- `r k < 2 n - k`, from `(r + 1) k < (r + 1)((1 - λ) n + 1) ≤ 2 n`.
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  by_cases hr1 : r + 1 ≤ 0
  · nlinarith
  · push Not at hr1
    have hmax : max (r + 1) 0 = r + 1 := max_eq_left hr1.le
    rw [hmax] at hn hgap
    have h7 : r + 1 + 1 < n * (2 - (r + 1) * (1 - t)) := by
      rwa [div_lt_iff₀ hgap] at hn
    have h8 : (r + 1) * k < (r + 1) * ((1 - t) * n + 1) := mul_lt_mul_of_pos_left hk2 hr1
    nlinarith

-- For `λ < φ`: voters `b ≻ a ≻ c` at `b`, voters `c ≻ b ≻ a` between `b` and `c`, and one voter
-- at distance `2` from every candidate, ranking `a ≻ c ≻ b`.
private theorem exists_lt_distortion_of_lt {t r : ℝ} (ht : 1 / 2 ≤ t) (ht1 : t < (√5 - 1) / 2)
    (hr : r < 2 + √5) :
    ∃ (V' : Type) (_ : Fintype V') (f : Profile (Fin 3) V' → Fin 3),
      (∀ σ, f σ ∈ weightedUncoveredSet σ t) ∧ ENNReal.ofReal r < distortion f := by
  classical
  have hr5 := sqrt_five_sq
  have hr0 := Real.sqrt_nonneg 5
  have hr3 : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  -- `max r 0 · λ < 2 + λ`.
  have hgap : 0 < 2 + t - max r 0 * t := by
    have h1 : max r 0 - 1 < 1 + √5 := by
      have : max r 0 < 2 + √5 := max_lt hr (by linarith)
      linarith
    -- `(max r 0 - 1) λ < 2`.
    by_cases hr1 : max r 0 ≤ 1
    · nlinarith
    · push Not at hr1
      have h2 : (max r 0 - 1) * t < (max r 0 - 1) * ((√5 - 1) / 2) :=
        mul_lt_mul_of_pos_left ht1 (by linarith)
      have h3 : (max r 0 - 1) * ((√5 - 1) / 2) ≤ (1 + √5) * ((√5 - 1) / 2) :=
        mul_le_mul_of_nonneg_right h1.le (by linarith)
      have h4 : (1 + √5) * ((√5 - 1) / 2) = 2 := by nlinarith
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * max r 0 + 3) / (2 + t - max r 0 * t))
  have hn2 : (2 : ℝ) ≤ n := by
    have : (2 * max r 0 + 3) / (2 + t - max r 0 * t) ≥ 1 := by
      rw [ge_iff_le, le_div_iff₀ hgap]
      have : 0 ≤ max r 0 * t := mul_nonneg (le_max_right _ _) (by linarith)
      nlinarith [le_max_right r 0]
    -- `n > 1` and `n` is a natural number.
    have h1 : (1 : ℝ) < n := lt_of_le_of_lt this hn
    have h2 : 1 < n := by exact_mod_cast h1
    exact_mod_cast h2
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have h1t : 0 ≤ (1 - t) * n := mul_nonneg (by linarith) hn0
  set k := ⌊(1 - t) * n⌋₊ with hk
  have hk1 : (k : ℝ) ≤ (1 - t) * n := Nat.floor_le h1t
  have hk2 : (1 - t) * n < k + 1 := Nat.lt_floor_add_one _
  have hkn : k + 1 ≤ n := by
    have : (k : ℝ) + 1 ≤ n := by nlinarith
    exact_mod_cast this
  set m := n - k - 1 with hm
  have hkm : (k : ℝ) + m + 1 = n := by
    rw [hm, Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n)]
    push_cast
    ring
  let R : Fin 3 → MathlibExt.Order.StrictTotalOrder (Fin 3) :=
    ![byRank ![1, 0, 2] (by decide), byRank ![2, 1, 0] (by decide),
      byRank ![0, 2, 1] (by decide)]
  let pv : Fin 3 → ℝ × ℝ := ![(2, 0), (3, 0), (2, 2)]
  let pc : Fin 3 → ℝ × ℝ := ![(0, 0), (2, 0), (4, 0)]
  have hcons : ∀ i x y, dist (pv i) (pc x) < dist (pv i) (pc y) → (R i).lt x y := by
    intro i x y
    fin_cases i <;> fin_cases x <;> fin_cases y <;>
      norm_num [pv, pc, R, byRank, Prod.dist_eq, Real.dist_eq]
  have hcard : (Fintype.card (Fin k ⊕ Fin m ⊕ Fin 1) : ℝ) = n := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast
    linarith
  have hmem : (0 : Fin 3) ∈
      weightedUncoveredSet (blockProfile (k := k) (m := m) (j := 1) R) t := by
    intro b hb
    rw [hcard]
    fin_cases b
    · exact absurd rfl hb
    · right
      refine ⟨2, by decide, by decide, ?_, ?_⟩
      · rw [card_supporters_block]
        norm_num [R, byRank]
        linarith
      · rw [card_supporters_block]
        norm_num [R, byRank]
        linarith
    · left
      rw [card_supporters_block]
      norm_num [R, byRank]
      linarith
  have hSCa : socialCost (blockMetric (k := k) (m := m) (j := 1) pv pc) 0 =
      2 * k + 3 * m + 2 := by
    rw [socialCost_block]
    norm_num [pv, pc, Prod.dist_eq, Real.dist_eq]
    ring
  have hSCb : socialCost (blockMetric (k := k) (m := m) (j := 1) pv pc) 1 = m + 2 := by
    rw [socialCost_block]
    norm_num [pv, pc, Prod.dist_eq, Real.dist_eq]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨Fin k ⊕ Fin m ⊕ Fin 1, inferInstance, ?_⟩
  refine exists_lt_distortion_of_election (b := 1) ht _ _ (isConsistent_block hcons) hmem
    (by rw [hSCa]; linarith) ?_
  rw [hSCa, hSCb]
  -- `r (m + 2) < r (λ n + 2) ≤ (2 + λ) n - 1 ≤ 2 k + 3 m + 2`.
  by_cases hr1 : r ≤ 0
  · nlinarith
  · push Not at hr1
    have hmax : max r 0 = r := max_eq_left hr1.le
    rw [hmax] at hn hgap
    have h7 : 2 * r + 3 < n * (2 + t - r * t) := by
      rwa [div_lt_iff₀ hgap] at hn
    have h8 : (m : ℝ) + 2 < t * n + 2 := by linarith
    have h9 : r * (m + 2) < r * (t * n + 2) := mul_lt_mul_of_pos_left h8 hr1
    nlinarith

-- The bound `2 + √5` is tight for the family: for every `λ ∈ [1/2, 1]` and `r < 2 + √5`, some
-- election with three candidates has a rule selecting from the `λ`-weighted uncovered set with
-- distortion above `r`.
theorem exists_lt_distortion_of_mem_Icc {t r : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hr : r < 2 + √5) :
    ∃ (V' : Type) (_ : Fintype V') (f : Profile (Fin 3) V' → Fin 3),
      (∀ σ, f σ ∈ weightedUncoveredSet σ t) ∧ ENNReal.ofReal r < distortion f := by
  rcases le_or_gt ((√5 - 1) / 2) t with h | h
  · exact exists_lt_distortion_of_le h ht.2 hr
  · exact exists_lt_distortion_of_lt ht.1 h hr

end Tight

/-! ### The theorem -/

/-- **Selecting from the golden-ratio weighted uncovered set gives distortion $2 + \sqrt 5$.**
Let $V$ be a finite set of $n$ voters and $C$ a finite nonempty set of candidates. A ranking profile
$\sigma$ gives each voter $v$ a strict total ranking $\succ_v$ of $C$, and $|ab|$ is the number of
voters $v$ with $a \succ_v b$. For a real number $\lambda$, the $\lambda$-weighted uncovered set
$W_\lambda(\sigma)$ consists of the candidates $a$ such that for every candidate $b \ne a$, either
$|ab| \ge (1 - \lambda) n$, or some candidate $c \notin \{a, b\}$ has $|ac| \ge (1 - \lambda) n$ and
$|cb| \ge \lambda n$. A pseudometric $d$ on the voters and the candidates is consistent with
$\sigma$ if $d(v, a) < d(v, b)$ implies $a \succ_v b$. The social cost of a candidate $c$ is
$\mathrm{SC}(c) = \sum_{v \in V} d(v, c)$. A voting rule $f$ picks a candidate $f(\sigma)$ for every
profile $\sigma$, and its metric distortion is the supremum, over all profiles $\sigma$ and all
pseudometrics $d$ consistent with $\sigma$, of
$\mathrm{SC}(f(\sigma)) / \min_{c \in C} \mathrm{SC}(c)$ in $[0, \infty]$, with $0/0 = 1$ and
$x/0 = \infty$ for $x > 0$. Let $\varphi = (\sqrt 5 - 1)/2$. Then:

1. $W_\lambda(\sigma)$ is nonempty for every profile $\sigma$ and every $\lambda \in [1/2, 1]$;
2. every rule $f$ with $f(\sigma) \in W_\varphi(\sigma)$ for every profile $\sigma$ has metric
   distortion at most $2 + \sqrt 5$;
3. such a rule exists, and $2 + \sqrt 5 < 5$;
4. the bound is tight for this family of rules: for every $\lambda \in [1/2, 1]$ and every real
   number $r < 2 + \sqrt 5$, there are a finite set of voters and a rule $f$ on three candidates
   with $f(\sigma) \in W_\lambda(\sigma)$ for every profile $\sigma$ and with metric distortion
   above $r$.

Source: derived here, for Lemma 3.2 (p. 6), Theorem 3.4 (p. 6) and Theorem 3.10 (p. 9) of
K. Munagala and K. Wang, *Improved metric distortion for deterministic social choice rules*,
EC 2019, arXiv:1905.01401v1 (the version read), with the weighted uncovered set of Definition 3.1
(p. 5), which are stated there for metrics, for the rule WeightedUncovered that picks the
alphabetically smallest candidate of $W_\varphi$ (Definition 3.3, p. 6), and, in Theorem 3.10,
for the alphabetically smallest candidate of the $\lambda$-weighted uncovered set at every
$\lambda \in [0, 1]$, which for $\lambda < 1/2$ is that of its Definition 3.9 (p. 9). -/
theorem weightedUncoveredSet_nonempty_and_distortion_le [Fintype V] [Finite C] [Nonempty C] :
    (∀ (σ : Profile C V) (t : ℝ), t ∈ Set.Icc (1 / 2 : ℝ) 1 →
      (weightedUncoveredSet σ t).Nonempty) ∧
    (∀ f : Profile C V → C, (∀ σ, f σ ∈ weightedUncoveredSet σ ((√5 - 1) / 2)) →
      distortion f ≤ ENNReal.ofReal (2 + √5)) ∧
    ((∃ f : Profile C V → C, ∀ σ, f σ ∈ weightedUncoveredSet σ ((√5 - 1) / 2)) ∧
      ENNReal.ofReal (2 + √5) < 5) ∧
    ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ r < 2 + √5,
      ∃ (V' : Type) (_ : Fintype V') (f : Profile (Fin 3) V' → Fin 3),
        (∀ σ, f σ ∈ weightedUncoveredSet σ t) ∧ ENNReal.ofReal r < distortion f := by
  have hφ : 1 / 2 ≤ (√5 - 1) / 2 := by
    have : 2 ≤ √5 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  refine ⟨fun σ t ht => weightedUncoveredSet_nonempty σ ht.1,
    fun f hf => distortion_le_of_forall_mem_weightedUncoveredSet hf,
    ⟨⟨fun σ => (weightedUncoveredSet_nonempty σ hφ).some,
      fun σ => (weightedUncoveredSet_nonempty σ hφ).some_mem⟩, ?_⟩,
    fun t ht r hr => exists_lt_distortion_of_mem_Icc ht hr⟩
  have h3 : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [show (5 : ENNReal) = ENNReal.ofReal 5 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)

end MathlibExt.GameTheory.SocialChoice.MetricDistortion
