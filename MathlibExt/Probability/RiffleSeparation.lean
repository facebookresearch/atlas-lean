/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RiffleShuffle
public import MathlibExt.Probability.ProbabilityMassFunction.SeparationDistance
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation in inverse riffle shuffling

Stable sorting by independent uniform pile labels gives the inverse shuffle. The reverse
deck is a least-likely outcome by the Bayer–Diaconis formula. Its likelihood ratio to a
uniform deck is exactly the probability that all labels are distinct, so separation is
the probability of a collision, not just bounded by it.

For binary passes the newest bit is primary and older bits break ties. Sorting after
every pass is therefore equivalent to sorting by a single uniform bit string per card.
The exact formula yields a separation window at $2\log_2 n$ passes; this is a different
metric and a different window from total variation. We work along integer subsequences
rather than treating a nonintegral number of shuffles as meaningful.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and
Mixing Times*, 2nd ed., §8.3, pp. 107–110. Their Props. 8.11–8.12 identify the birthday
event and analyze its probability. For the origins see D. Aldous and P. Diaconis (1986)
and D. Bayer and P. Diaconis (1992); we use the existing proof of the latter's Thm. 3.
-/

noncomputable section
open Finset MetaMathlibExt MeasureTheory Filter Real
open scoped ENNReal Topology

namespace MathlibExt.Probability.RiffleShuffle

/-- **Inverse riffle shuffle.** Give each of $n$ cards an independent uniform label in
`Fin a`, for $a>0$, then sort the cards stably by label. The permutation sends a new
position to the card occupying it, so the output is the inverse shuffle.

Source: Levin and Peres, *Markov Chains and Mixing Times*, 2nd ed.,
[§8.3, pp. 108–109](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=124). -/
@[expose] public def inverseLaw (n a : ℕ) [NeZero a] : PMF (Equiv.Perm (Fin n)) :=
  (PMF.uniformFintype (Fin n → Fin a)).map Tuple.sort

private lemma uniform_map {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq β]
    (g : α → β) (y : β) :
    pmfReal ((PMF.uniformFintype α).map g) y =
      ((univ.filter fun x ↦ g x = y).card : ℝ) / Fintype.card α := by
  rw [pmfReal, PMF.map_apply, tsum_fintype]
  simp_rw [PMF.uniformFintype_apply, eq_comm (a := y)]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [div_eq_mul_inv]

private lemma mass (n a : ℕ) [NeZero a] (σ : Equiv.Perm (Fin n)) :
    pmfReal (inverseLaw n a) σ = ((a + n - risingSequences σ⁻¹).choose n : ℝ) / (a : ℝ) ^ n := by
  have h := card_sort_eq n a σ⁻¹
  simp only [inv_inv] at h
  rw [inverseLaw, uniform_map]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  congr 1; norm_cast

private lemma rev_rises (m : ℕ) :
    risingSequences (Fin.revPerm : Equiv.Perm (Fin (m + 1)))⁻¹ = m + 1 := by
  rw [risingSequences_succ]; simp [Fin.revPerm, Nat.add_comm]

private lemma min_count (n a : ℕ) (σ : Equiv.Perm (Fin n)) :
    a.choose n ≤ (a + n - risingSequences σ⁻¹).choose n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [risingSequences_succ]; apply Nat.choose_le_choose
    have h := (univ.filter fun i : Fin m ↦ (σ⁻¹)⁻¹ i.succ < (σ⁻¹)⁻¹ i.castSucc).card_le_univ
    simp only [Fintype.card_fin] at h; omega

/-- **The reverse deck minimizes the inverse-shuffle probability.** Its mass is
$\binom{a}{n}/a^n$, zero if $a<n$. Ties in a stable sort cannot produce this ordering.
The empty deck has mass one.

Source: derived here from the Bayer–Diaconis formula (1992, Thm. 3) and the rising
sequences in Levin and Peres,
[§8.3, p. 107](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=123). -/
public theorem reverse_least (n a : ℕ) [NeZero a] :
    pmfReal (inverseLaw n a) Fin.revPerm = (a.choose n : ℝ) / (a : ℝ) ^ n ∧
    ∀ σ, pmfReal (inverseLaw n a) Fin.revPerm ≤ pmfReal (inverseLaw n a) σ := by
  have eq : pmfReal (inverseLaw n a) Fin.revPerm = (a.choose n : ℝ) / (a : ℝ) ^ n := by
    rw [mass]; cases n with
    | zero => simp
    | succ m => rw [rev_rises]; simp
  refine ⟨eq, fun σ ↦ ?_⟩; rw [eq, mass]; apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast min_count n a σ

private lemma uni (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    pmfReal (PMF.uniformFintype _) σ = (n.factorial : ℝ)⁻¹ := by
  simp [pmfReal, Fintype.card_perm]

/-- **Exact separation of an inverse riffle shuffle.** For $a>0$ equiprobable labels
on $n$ cards, separation from uniform is $1-(a)_n/a^n$, where $(a)_n$ is the falling
factorial. This is separation, not total variation.

Source: proved here by taking the least-mass arrangement in the Bayer–Diaconis formula
(1992, Thm. 3); compare the no-collision bound of Levin and Peres,
[§8.3, Prop. 8.12, pp. 109–110](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=125). -/
public theorem separation_exact (n a : ℕ) [NeZero a] :
    separationDistance (inverseLaw n a) (PMF.uniformFintype _) =
      1 - (a.descFactorial n : ℝ) / (a : ℝ) ^ n := by
  obtain ⟨least, lb⟩ := reverse_least n a
  have support (σ : Equiv.Perm (Fin n)) : pmfReal (PMF.uniformFintype _) σ ≠ 0 := by
    rw [uni]; positivity
  have eq : 1 - pmfReal (inverseLaw n a) Fin.revPerm /
      pmfReal (PMF.uniformFintype (Equiv.Perm (Fin n))) Fin.revPerm =
      1 - (a.descFactorial n : ℝ) / (a : ℝ) ^ n := by
    rw [least, uni, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; simp only [div_inv_eq_mul]; ring
  unfold separationDistance; rw [← eq]; apply le_antisymm
  · apply max'_le; intro z hz; obtain ⟨σ, _, rfl⟩ := mem_image.mp hz
    rw [uni, uni]; gcongr; exact lb σ
  · apply le_max'; apply mem_image_of_mem; simp [support]

/-- **Birthday interpretation of separation.** For the independent uniform labels
actually used by the inverse shuffle, the probability that some two cards share a label
equals separation from a uniform deck. In particular the full separation obstruction,
not merely a bound, is visible in the labels before sorting.

Source: Levin and Peres,
[Props. 8.11–8.12, p. 109](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=125)
for the birthday event; equality with separation is derived here. -/
public theorem separation_collision (n a : ℕ) [NeZero a] :
    separationDistance (inverseLaw n a) (PMF.uniformFintype _) =
      (PMF.uniformFintype (Fin n → Fin a)).toMeasure.real {f | ¬ Function.Injective f} := by
  classical
  let P := (PMF.uniformFintype (Fin n → Fin a)).toMeasure
  let inj := {f : Fin n → Fin a | Function.Injective f}
  have eq : Fintype.card inj = a.descFactorial n := by
    calc
      _ = Fintype.card (Fin n ↪ Fin a) :=
        Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)
      _ = _ := by rw [Fintype.card_embedding_eq]; simp
  change _ = P.real injᶜ
  rw [separation_exact, probReal_compl_eq_one_sub (Set.toFinite inj).measurableSet,
    measureReal_def]
  dsimp only [P]; rw [PMF.toMeasure_uniformFintype_apply _ (Set.toFinite _).measurableSet, eq]
  simp [ENNReal.toReal_div]

/-- **Tie-free mass of each inverse-shuffle outcome.** The joint probability that there
is no label collision and that the shuffle yields a specified permutation is
$\binom{a}{n}/a^n$. Thus it is constant in the permutation, even when $a<n$ and
conditioning on distinctness would not be defined.

Source: Levin and Peres,
[§8.3, Prop. 8.11, p. 109](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=125)
for uniform ordering of distinct bit strings; the unconditional mass is evaluated here. -/
public theorem tie_free_mass (n a : ℕ) [NeZero a] (σ : Equiv.Perm (Fin n)) :
    (PMF.uniformFintype (Fin n → Fin a)).toMeasure.real
      {f | Function.Injective f ∧ Tuple.sort f = σ} = (a.choose n : ℝ) / (a : ℝ) ^ n := by
  classical
  let s := {f : Fin n → Fin a | Function.Injective f ∧ Tuple.sort f = σ}
  have h : Fintype.card s = a.choose n := (Fintype.card_subtype _).trans (card_sort_injective n a σ)
  rw [measureReal_def, PMF.toMeasure_uniformFintype_apply _ (Set.toFinite s).measurableSet, h]
  simp [ENNReal.toReal_div]

private lemma no_tie_prod (n a : ℕ) (ha : 0 < a) (h : n ≤ a) :
    (a.descFactorial n : ℝ) / (a : ℝ) ^ n = ∏ i ∈ range n, (1 - (i : ℝ) / a) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    show (a : ℝ) ^ n = ∏ _i ∈ range n, (a : ℝ) by simp]
  rw [← prod_div_distrib]; apply prod_congr rfl; intro i hi
  rw [Nat.cast_sub ((mem_range.mp hi).le.trans h)]; field_simp

private lemma sum_ratio (n a : ℕ) :
    (∑ i ∈ range n, (i : ℝ) / a) = (n : ℝ) * ((n : ℝ) - 1) / (2 * a) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := congrArg (fun k : ℕ ↦ (k : ℝ)) (sum_range_id_mul_two (n + 1))
    simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_sum,
      Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h
    rw [← sum_div]; push_cast; linear_combination (1 / (2 * (a : ℝ))) * h

private lemma weight_upper (n a : ℕ) (ha : 0 < a) :
    (a.descFactorial n : ℝ) / (a : ℝ) ^ n ≤ exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * a))) := by
  by_cases h : n ≤ a
  · rw [no_tie_prod n a ha h, ← sum_ratio, ← sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro i hi; apply sub_nonneg.mpr; rw [div_le_one (by positivity)]
      exact_mod_cast (mem_range.mp hi).le.trans h
    · intro i _; linarith [Real.add_one_le_exp (-((i : ℝ) / a))]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp [Real.exp_nonneg]

private lemma weight_lower (n a : ℕ) (h : n < a) :
    exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * a)) / (1 - (n : ℝ) / a)) ≤
      (a.descFactorial n : ℝ) / (a : ℝ) ^ n := by
  have ha : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hn : 0 < 1 - (n : ℝ) / a := sub_pos.mpr ((div_lt_one ha).mpr (by exact_mod_cast h))
  rw [no_tie_prod n a (by omega) h.le, ← sum_ratio, ← sum_neg_distrib, sum_div, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le); intro i hi
  have le : (i : ℝ) / a ≤ (n : ℝ) / a := by gcongr; exact_mod_cast (mem_range.mp hi).le
  have pos : 0 < 1 - (i : ℝ) / a := by linarith
  rw [← Real.le_log_iff_exp_le pos]
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos pos)
  have eq : 1 - (1 - (i : ℝ) / a)⁻¹ = -((i : ℝ) / a) / (1 - (i : ℝ) / a) := by
    generalize (i : ℝ) / a = z at pos ⊢; field_simp; ring
  rw [eq, div_le_div_iff₀ hn pos]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (by positivity)); linarith

/-- **Birthday window for separation.** Along any sequence of growing decks and positive
alphabet sizes with $n^2/a\to\lambda$ finite, separation tends to
$1-\exp(-\lambda/2)$. This includes $\lambda=0$ and allows subsequences of deck sizes.

Source: Levin and Peres,
[Prop. 8.12, pp. 109–110](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=125)
for the no-collision product and its limit; the exact separation profile is derived here. -/
public theorem separation_profile (n a : ℕ → ℕ) [∀ k, NeZero (a k)] {L : ℝ}
    (grow : Tendsto n atTop atTop) (scale : Tendsto (fun k ↦ (n k : ℝ) ^ 2 / a k) atTop (𝓝 L)) :
    Tendsto (fun k ↦ separationDistance (inverseLaw (n k) (a k)) (PMF.uniformFintype _))
      atTop (𝓝 (1 - exp (-L / 2))) := by
  have big := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp grow
  have inv := tendsto_inv_atTop_zero.comp big
  have small : Tendsto (fun k ↦ (n k : ℝ) / a k) atTop (𝓝 0) := by
    have h := scale.mul inv; rw [mul_zero] at h; apply h.congr'
    filter_upwards [grow.eventually_gt_atTop 0] with k hk
    change (n k : ℝ) ^ 2 / a k * (n k : ℝ)⁻¹ = (n k : ℝ) / a k; field_simp
  have rates : Tendsto (fun k ↦ (n k : ℝ) * ((n k : ℝ) - 1) / (2 * a k)) atTop (𝓝 (L / 2)) := by
    have h := (scale.sub small).div_const 2; rw [sub_zero] at h; apply h.congr; intro k; ring
  have hi := Real.continuous_exp.continuousAt.tendsto.comp rates.neg
  have lo := Real.continuous_exp.continuousAt.tendsto.comp
    (rates.neg.div ((tendsto_const_nhds (x := (1 : ℝ))).sub small) (by norm_num))
  have lim : Tendsto (fun k ↦ ((a k).descFactorial (n k) : ℝ) / (a k : ℝ) ^ (n k))
      atTop (𝓝 (exp (-(L / 2)))) := by
    simp only [sub_zero, div_one] at lo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi _
      (Eventually.of_forall (fun k ↦ weight_upper _ _ (Nat.pos_of_ne_zero (NeZero.ne (a k)))))
    filter_upwards [small.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with k hk
    have p : 0 < a k := Nat.pos_of_ne_zero (NeZero.ne _)
    exact weight_lower _ _
      (by exact_mod_cast (div_lt_one (show 0 < (a k : ℝ) by exact_mod_cast p)).mp hk)
  simp_rw [separation_exact]
  simpa [neg_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub lim

/-- **Separation before the birthday window.** If the deck size grows and $n^2/a$ tends
to infinity, separation tends to one. This includes the regime $a<n$ with unreachable
decks, without assuming that $a$ eventually exceeds $n$.

Source: derived here from the birthday product of Levin and Peres,
[Prop. 8.12, pp. 109–110](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=125). -/
public theorem separation_before (n a : ℕ → ℕ) [∀ k, NeZero (a k)] (grow : Tendsto n atTop atTop)
    (scale : Tendsto (fun k ↦ (n k : ℝ) ^ 2 / a k) atTop atTop) :
    Tendsto (fun k ↦ separationDistance (inverseLaw (n k) (a k)) (PMF.uniformFintype _))
      atTop (𝓝 1) := by
  have m := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (scale.atTop_div_const (by norm_num : (0 : ℝ) < 4))
  have lim : Tendsto (fun k ↦ ((a k).descFactorial (n k) : ℝ) / (a k : ℝ) ^ (n k)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds m
      (Eventually.of_forall (fun k ↦ by positivity))
    filter_upwards [grow.eventually_ge_atTop 2] with k hk
    apply (weight_upper _ _ (Nat.pos_of_ne_zero (NeZero.ne (a k)))).trans
    apply Real.exp_le_exp.mpr; apply neg_le_neg
    have p : 0 < (a k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    have g : (2 : ℝ) ≤ n k := by exact_mod_cast hk
    dsimp; field_simp; nlinarith
  simp_rw [separation_exact]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub lim

/-- **Successive inverse binary riffles.** Start in identity order. In each round give
one bit to each original card, read those bits in the current deck order and stably sort.
The bit in position `Fin.last t` is the newest bit. A uniform history is exactly an array
of independent fair bits, one per card per round.

Source: Levin and Peres,
[§8.3, pp. 108–109, Fig. 8.3](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=125). -/
@[expose] public def binaryPasses {n : ℕ} : (t : ℕ) → (Fin n → Fin t → Fin 2) → Equiv.Perm (Fin n)
  | 0, _ => 1
  | t + 1, bits =>
    let σ := binaryPasses t (fun i ↦ Fin.init (bits i))
    σ * Tuple.sort (fun j ↦ bits (σ j) (Fin.last t))

private def code : (t : ℕ) → (Fin t → Fin 2) ≃ Fin (2 ^ t)
  | 0 => (Equiv.ofUnique _ (Fin 1)).trans (finCongr (pow_zero 2).symm)
  | t + 1 => (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ Fin 2)).symm |>.trans
      ((Equiv.refl _).prodCongr (code t)) |>.trans finProdFinEquiv
        |>.trans (finCongr (pow_succ' 2 t).symm)

-- A high digit step increases the combined label even if the low digit drops.
private lemma digit_lt {a b : ℕ} (l l' : Fin a) {h h' : Fin b} (lt : h < h') :
    l.val + a * h.val < l'.val + a * h'.val := by
  have e := Nat.mul_le_mul_left a (show h.val + 1 ≤ h'.val from lt)
  rw [Nat.mul_add, Nat.mul_one] at e; omega

private lemma sort_digits {n a b c : ℕ} (l : Fin n → Fin a) (h : Fin n → Fin b)
    (z : Fin n → Fin c) (hz : ∀ i, (z i).val = (l i).val + a * (h i).val) :
    Tuple.sort l * Tuple.sort (h ∘ Tuple.sort l) = Tuple.sort z := by
  let σ := Tuple.sort l; let τ := Tuple.sort (h ∘ σ)
  have sm := Tuple.monotone_sort l; have tm := Tuple.monotone_sort (h ∘ σ)
  have ss := (Tuple.eq_sort_iff (σ := σ) (f := l)).mp rfl |>.2
  have ts := (Tuple.eq_sort_iff (σ := τ) (f := h ∘ σ)).mp rfl |>.2
  change σ * τ = Tuple.sort z; rw [Tuple.eq_sort_iff]; constructor
  · intro i j ij
    change (z (σ (τ i))).val ≤ (z (σ (τ j))).val; rw [hz, hz]
    rcases (tm ij).lt_or_eq with lt | eq
    · exact (digit_lt _ _ lt).le
    · change h (σ (τ i)) = h (σ (τ j)) at eq
      rw [eq]
      exact Nat.add_le_add_right (show (l (σ (τ i))).val ≤ (l (σ (τ j))).val from sm (ts ij eq)) _
  · intro i j ij e
    have ev := congrArg Fin.val e; change (z (σ (τ i))).val = (z (σ (τ j))).val at ev
    rw [hz, hz] at ev
    have he : h (σ (τ i)) = h (σ (τ j)) := (tm ij).eq_of_not_lt (fun lt ↦ (digit_lt _ _ lt).ne ev)
    rw [he] at ev; exact ss (ts ij he) (Fin.ext (Nat.add_right_cancel ev))

private lemma passes_code {n : ℕ} (t : ℕ) (bits : Fin n → Fin t → Fin 2) :
    binaryPasses t bits = Tuple.sort (fun i ↦ code t (bits i)) := by
  induction t with
  | zero =>
    symm; apply Tuple.sort_eq_refl_iff_monotone.mpr; intro i j _
    have eq : bits i = bits j := Subsingleton.elim _ _; simp [eq]
  | succ t ih =>
    rw [binaryPasses, ih]
    apply sort_digits (fun i ↦ code t (Fin.init (bits i))) (fun i ↦ bits i (Fin.last t))
    intro i; rfl

private lemma map_equiv_uniform {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  classical
  ext b
  rw [PMF.map_apply, ← e.symm.tsum_eq]
  simp [Fintype.card_congr e]

/-- **The law after actual binary passes.** Stable sorting after each of $t$ fresh bit
assignments agrees in law with one inverse $2^t$-shuffle. This includes zero passes.

Source: Levin and Peres,
[§8.3, pp. 108–109, Fig. 8.3](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=125):
earlier passes break ties in the latest bit. -/
public theorem binary_law (n t : ℕ) :
    (PMF.uniformFintype (Fin n → Fin t → Fin 2)).map (binaryPasses t) = inverseLaw n (2 ^ t) := by
  let e := Equiv.piCongrRight (fun _ : Fin n ↦ code t)
  have step : binaryPasses (n := n) t = Tuple.sort ∘ e := funext (passes_code t)
  rw [step, ← PMF.map_comp, map_equiv_uniform]; rfl

/-- **Separation profile after repeated binary passes.** If the deck sizes tend to
infinity and $n^2/2^t\to L$, then separation from uniform after $t$ independent inverse
riffles tends to $1-e^{-L/2}$. Stating the limit along sequences keeps the integer-round
lattice explicit.

Source: Levin and Peres,
[Prop. 8.12, pp. 109–110](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=125)
for the birthday asymptotic; separation equality is derived here. -/
public theorem binary_profile (n t : ℕ → ℕ) {L : ℝ} (grow : Tendsto n atTop atTop)
    (scale : Tendsto (fun k ↦ (n k : ℝ) ^ 2 / (2 : ℝ) ^ (t k)) atTop (𝓝 L)) :
    Tendsto (fun k ↦ separationDistance
      ((PMF.uniformFintype (Fin (n k) → Fin (t k) → Fin 2)).map (binaryPasses (t k)))
      (PMF.uniformFintype _)) atTop (𝓝 (1 - exp (-L / 2))) := by
  simp_rw [binary_law]; exact separation_profile n (fun k ↦ 2 ^ (t k)) grow (by simpa using scale)

end MathlibExt.Probability.RiffleShuffle
