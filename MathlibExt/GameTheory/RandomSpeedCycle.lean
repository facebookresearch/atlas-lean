/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import all MathlibExt.Probability.Combinatorics.SecondMomentMethod
import Mathlib.Tactic

/-!
# Random-speed paths on a cycle

**A logarithmic guarantee for a cyclic coincidence game.**
On a cycle of $n\ge2$ sites, a token advancing at a uniformly random speed from an independent
uniform phase meets any prescribed sequence of $n$ sites with probability at least a universal
positive constant divided by $\log n$. The other sequence need not respect adjacency.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), §3.3.2, Proposition 3.3.2, pp. 64–65, for the inverse-logarithmic
bound with an unspecified positive constant. The natural logarithm, range $n\ge2$, half-open
sampling convention, and explicit constants used below are fixed or proved here.
-/

public section

namespace MathlibExt.GameTheory.RandomSpeedCycle

open Set MeasureTheory Finset
open MathlibExt.Probability.Combinatorics.SecondMomentMethod
open scoped ENNReal

/-- **Position of the random-speed token.**
Given a cycle of natural size $n>0$, a natural time $t$, speed $b$ and phase $a$ in the real
unit interval, the site is $\lfloor na+tb\rfloor$ reduced modulo $n$. The two parameters are
chosen once, not sampled afresh on each turn. The formula uses natural flooring (zero below
zero) outside the unit square; for $n=0$ no reduction is made and there is no cycle site.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), §3.3.2, p. 64, for the floor-and-reduce random-speed path. The
half-open parameter domain, wrap convention, and total formula outside play are defined here. -/
@[expose] noncomputable def site (n t : ℕ) (w : ℝ × ℝ) : ℕ := ⌊(n : ℝ) * w.2 + t * w.1⌋₊ % n

/-- **Legal motion on the cycle.**
For natural $n>0$ and $t\ge0$ and real parameters $0\le a,b<1$, the site at time $t+1$
is below $n$ and either stays fixed or advances by one modulo $n$. This is an admissible path
for the token that may only stay or move to an adjacent vertex.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), §§3.3.1–2, pp. 63–64, for legal paths and the random-speed rule.
The precise staying-or-advancing formula, including wraparound and its stated parameter
range, is proved here. -/
theorem legal_step (n t : ℕ) (hn : 0 < n) (w : ℝ × ℝ)
    (hb : w.1 ∈ Set.Ico 0 1) (ha : w.2 ∈ Set.Ico 0 1) :
    site n (t + 1) w < n ∧
      (site n (t + 1) w = site n t w ∨ site n (t + 1) w = (site n t w + 1) % n) := by
  refine ⟨Nat.mod_lt _ hn, ?_⟩
  let x := (n : ℝ) * w.2 + t * w.1
  have hx : 0 ≤ x := add_nonneg (mul_nonneg (by positivity) ha.1) (mul_nonneg (by positivity) hb.1)
  have lo := Nat.floor_mono (show x ≤ x + w.1 by linarith [hb.1])
  have hi : ⌊x + w.1⌋₊ < ⌊x⌋₊ + 2 := (Nat.floor_lt (add_nonneg hx hb.1)).mpr (by
    push_cast; linarith [Nat.lt_floor_add_one x, hb.2])
  unfold site; rw [Nat.cast_add, Nat.cast_one, add_mul]
  simp only [one_mul, ← add_assoc]; change ⌊x + w.1⌋₊ % n = _ ∨ _
  rcases (show ⌊x + w.1⌋₊ = ⌊x⌋₊ ∨ ⌊x + w.1⌋₊ = ⌊x⌋₊ + 1 by omega) with h | h
  · exact Or.inl (congrArg (· % n) h)
  · right; rw [h, Nat.mod_add_mod]

private noncomputable abbrev U : Measure ℝ := volume.restrict (Set.Ico 0 1)
private noncomputable abbrev law := U.prod U
private instance : IsProbabilityMeasure U := ⟨by simp [U]⟩

private def strip (N t r : ℝ) : Set (ℝ × ℝ) := {w | N * w.2 + t * w.1 ∈ Set.Ico r (r + 1)}
private def hit (n t r : ℕ) := strip n t r ∪ strip n t ((r : ℝ) + n)

private theorem measurable_strip (N t r : ℝ) : MeasurableSet (strip N t r) :=
  measurableSet_Ico.preimage
    ((measurable_const.mul measurable_snd).add (measurable_const.mul measurable_fst))
private theorem measurable_hit (n t r : ℕ) : MeasurableSet (hit n t r) :=
  (measurable_strip ..).union (measurable_strip ..)

private theorem section_formula (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) :
    law.real E = ∫ b, U.real (Prod.mk b ⁻¹' E) ∂U := by
  rw [measureReal_def, Measure.prod_apply hE, ← integral_toReal
    (measurable_measure_prodMk_left hE).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
  rfl

private theorem strip_section {N : ℝ} (hN : 0 < N) (t r b : ℝ) :
    Prod.mk b ⁻¹' strip N t r = Set.Ico ((r - t * b) / N) ((r + 1 - t * b) / N) := by
  ext a; change (_ ≤ _ ∧ _ < _) ↔ (_ ≤ _ ∧ _ < _)
  rw [div_le_iff₀ hN, lt_div_iff₀ hN]; constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

private theorem clip (l u : ℝ) : U.real (Set.Ico l u) = max (min u 1 - max l 0) 0 := by
  rw [U, measureReal_restrict_apply measurableSet_Ico, Set.Ico_inter_Ico, Real.volume_real_Ico]

private theorem hit_section {n t r : ℕ} (ht : t < n) (hr : r < n) {b : ℝ} (hb : b ∈ Set.Ico 0 1) :
    U.real (Prod.mk b ⁻¹' hit n t r) = 1 / (n : ℝ) := by
  have hN : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let l := ((r : ℝ) - t * b) / n
  let u := ((r : ℝ) + 1 - t * b) / n
  have h1 : u = l + 1 / n := by dsimp [u, l]; ring
  have u1 : u ≤ 1 := (div_le_one hN).mpr (by
    have nonneg := mul_nonneg (Nat.cast_nonneg t) hb.1
    have upper : (r : ℝ) + 1 ≤ n := by exact_mod_cast hr
    linarith)
  have hn : (1 : ℝ) / n ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast (by omega : 1≤n))
  have l1 : -1 ≤ l := (le_div_iff₀ hN).mpr (by
    have bound := mul_le_mul_of_nonneg_left hb.2.le (Nat.cast_nonneg t)
    have tn : (t : ℝ) ≤ n := by exact_mod_cast ht.le
    linarith [show 0 ≤ (r : ℝ) by positivity])
  rw [hit, Set.preimage_union, strip_section hN, strip_section hN,
    show ((r : ℝ) + n - t * b) / n = l + 1 by dsimp [l]; field_simp; ring,
    show ((r : ℝ) + n + 1 - t * b) / n = u + 1 by dsimp [u]; field_simp; ring]
  change U.real (Set.Ico l u ∪ Set.Ico (l + 1) (u + 1)) = _
  have disj : Disjoint (Set.Ico l u) (Set.Ico (l + 1) (u + 1)) :=
    Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge hy.1) (lt_of_lt_of_le hx.2 (by linarith))
  rw [measureReal_union disj measurableSet_Ico, clip, clip]
  rw [min_eq_left u1, max_eq_left (by linarith : 0 ≤ l + 1)]
  have hu : l ≤ u := by linarith [one_div_pos.mpr hN]
  simp only [min_def, max_def]; split_ifs <;> linarith

private theorem single {n t r : ℕ} (ht : t < n) (hr : r < n) :
    law.real (hit n t r) = 1 / (n : ℝ) := by
  rw [section_formula _ (measurable_hit ..)]
  calc _ = ∫ _ : ℝ, 1 / (n : ℝ) ∂U := integral_congr_ae (by
         filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with b hb
         exact hit_section ht hr hb)
       _ = _ := by simp

-- Two prescribed lifted sites restrict the speed to a window of length 2/j, and for each
-- such speed the admissible phases occupy at most 1/n of the unit interval.
private theorem two_strips {N : ℝ} (hN : 0 < N) (t r s j : ℝ) (hj : 0 < j) :
    law.real (strip N t r ∩ strip N (t + j) s) ≤ 2 / j / N := by
  let W := Set.Icc ((s - r - 1) / j) ((s - r + 1) / j)
  have window {b a : ℝ} (h : (b, a) ∈ strip N t r ∩ strip N (t + j) s) : b ∈ W := by
    obtain ⟨⟨u, v⟩, ⟨x, y⟩⟩ := h
    change _ ≤ b ∧ b ≤ _; rw [div_le_iff₀ hj, le_div_iff₀ hj]
    change r ≤ N * a + t * b at u; change N * a + t * b < r + 1 at v
    change s ≤ N * a + (t + j) * b at x; change N * a + (t + j) * b < s + 1 at y
    constructor <;> nlinarith
  have bound (b : ℝ) : U.real (Prod.mk b ⁻¹' (strip N t r ∩ strip N (t + j) s)) ≤
      W.indicator (fun _ => 1 / N) b := by
    by_cases h : b ∈ W
    · rw [indicator_of_mem h]
      calc _ ≤ U.real (Prod.mk b ⁻¹' strip N t r) :=
               measureReal_mono (preimage_mono inter_subset_left)
           _ ≤ _ := by
             rw [strip_section hN, clip]
             apply max_le _ (by positivity)
             calc _ ≤ (r + 1 - t * b) / N - (r - t * b) / N :=
                    sub_le_sub (min_le_left ..) (le_max_left ..)
                  _ = _ := by ring
    · rw [indicator_of_notMem h, show Prod.mk b ⁻¹' (strip N t r ∩ strip N (t + j) s) = ∅ from
        eq_empty_iff_forall_notMem.mpr fun a ha => h (window ha)]; simp
  have hm := (measurable_strip N t r).inter (measurable_strip N (t + j) s)
  rw [section_formula _ hm]
  calc _ ≤ ∫ b, W.indicator (fun _ => 1 / N) b ∂U := by
         apply integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
           ((integrable_const _).indicator measurableSet_Icc) (ae_of_all _ bound)
       _ = U.real W * (1 / N) := by
         rw [integral_indicator measurableSet_Icc, setIntegral_const]; rfl
       _ ≤ (2 / j) * (1 / N) := by
         gcongr
         calc U.real W ≤ volume.real W := by
                rw [U, measureReal_restrict_apply measurableSet_Icc]
                exact measureReal_mono inter_subset_left (by
                  dsimp [W]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
              _ = _ := by
                rw [Real.volume_real_Icc_of_le ((div_le_div_iff_of_pos_right hj).mpr (by linarith))]
                ring
       _ = _ := by ring

private theorem two_hits {n t m : ℕ} (hn : 0 < n) (h : t < m) (r s : ℕ) :
    law.real (hit n t r ∩ hit n m s) ≤ 8 / ((m : ℝ) - t) / n := by
  let j : ℝ := m - t
  have hj : 0 < j := sub_pos.mpr (by exact_mod_cast h)
  have H (x y : ℝ) : law.real (strip n t x ∩ strip n m y) ≤ 2 / j / n := by
    simpa only [show (t : ℝ) + j = m by dsimp [j]; ring] using
      two_strips (N := n) (by exact_mod_cast hn) (t : ℝ) x y j hj
  unfold hit; rw [inter_union_distrib_left, union_inter_distrib_right, union_inter_distrib_right]
  apply (measureReal_union_le _ _).trans
  have a := measureReal_union_le (μ := law)
    (strip n t r ∩ strip n m s) (strip n t ((r : ℝ) + n) ∩ strip n m s)
  have b := measureReal_union_le (μ := law)
    (strip n t r ∩ strip n m ((s : ℝ) + n))
    (strip n t ((r : ℝ) + n) ∩ strip n m ((s : ℝ) + n))
  linarith [H r s, H ((r : ℝ) + n) s, H r ((s : ℝ) + n), H ((r : ℝ) + n) ((s : ℝ) + n),
    show 8 / ((m : ℝ) - t) / n = 4 * (2 / j / n) by dsimp [j]; ring]

private theorem hit_iff {n t : ℕ} (ht : t < n) (r : Fin n) (w : ℝ × ℝ)
    (hb : w.1 ∈ Set.Ico 0 1) (ha : w.2 ∈ Set.Ico 0 1) : w ∈ hit n t r.val ↔ site n t w = r.val := by
  let x := (n : ℝ) * w.2 + t * w.1
  have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx : 0 ≤ x := add_nonneg (mul_nonneg hn.le ha.1) (mul_nonneg (Nat.cast_nonneg _) hb.1)
  have h2 : x < ((n + n : ℕ):ℝ) := by
    dsimp [x]; push_cast
    have a := mul_lt_mul_of_pos_left ha.2 hn
    have b := mul_le_mul_of_nonneg_left hb.2.le (Nat.cast_nonneg t)
    have : (t : ℝ) < n := by exact_mod_cast ht
    linarith
  have h2' := (Nat.floor_lt hx).mpr h2
  have band (k : ℕ) : x ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) ↔ ⌊x⌋₊ = k := by
    change (_ ≤ _ ∧ _ < _) ↔ _
    rw [← Nat.le_floor_iff hx, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Nat.floor_lt hx]; omega
  change (x ∈ Set.Ico (r.val : ℝ) (r.val + 1) ∨
    x ∈ Set.Ico ((r.val : ℝ) + n) (r.val + n + 1)) ↔ ⌊x⌋₊ % n = r.val
  rw [← Nat.cast_add, band, band]
  by_cases lt : ⌊x⌋₊ < n
  · rw [Nat.mod_eq_of_lt lt]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ ⌊x⌋₊), Nat.mod_eq_of_lt (by omega)]; omega

-- Sum the symmetric intersections by adding the last row and the last column. A time lag
-- contributes its reciprocal, so each triangular row is bounded by a harmonic sum.
private theorem square_bound {n : ℕ} (hn : 0 < n) (R : ℕ → Fin n) :
    ∑ t ∈ range n, ∑ s ∈ range n, law.real (hit n t (R t) ∩ hit n s (R s)) ≤
      1 + 16 * (harmonic n : ℝ) := by
  let M (t s : ℕ) := law.real (hit n t (R t) ∩ hit n s (R s))
  have row (m : ℕ) (hm : m < n) : ∑ i ∈ range m, M i m ≤ (8 / n) * (harmonic n : ℝ) := by
    calc _ ≤ ∑ i ∈ range m, (8 / n) * (((m - i : ℕ):ℝ)⁻¹) := by
           apply sum_le_sum; intro i hi
           have lt := mem_range.mp hi
           rw [Nat.cast_sub lt.le]; apply (two_hits hn lt _ _).trans_eq; ring
         _ = (8 / n) * (harmonic m : ℝ) := by
           rw [← mul_sum]; congr 1
           rw [← sum_range_reflect]
           simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
           refine sum_congr rfl fun i hi => ?_
           rw [show m - (m - 1 - i) = i + 1 by have := mem_range.mp hi; omega]
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
           exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hm.le)
             (fun _ _ _ => by positivity)
  have aux (m : ℕ) (hm : m ≤ n) : ∑ t ∈ range m, ∑ s ∈ range m, M t s ≤
      (m : ℝ) / n * (1 + 16 * (harmonic n : ℝ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have old := ih (by omega)
      have r := row m hm
      have comm (i : ℕ) : M m i = M i m := by simp [M, Set.inter_comm]
      have diag : M m m = 1 / (n : ℝ) := by
        simpa only [M, Set.inter_self] using single hm (R m).isLt
      rw [sum_range_succ]; simp_rw [sum_range_succ (n := m)]
      rw [sum_add_distrib, diag, sum_congr rfl (fun i (_ : i ∈ range m) => comm i)]
      push_cast; linarith [show ((m : ℝ) + 1) / n * (1 + 16 * (harmonic n : ℝ)) =
        m / n * (1 + 16 * (harmonic n : ℝ)) + 2 * ((8 / n) * (harmonic n : ℝ)) + 1 / n by ring]
  simpa [M, Nat.ne_of_gt hn] using aux n le_rfl

/-- **Coincidence probability for a prescribed sequence.**
On a cycle of $n$ sites, where $n$ is a positive integer, fix a sequence $R$ of $n$ sites.
Choose speed $b$ and initial phase $a$ independently and uniformly on $[0,1)$. The payoff is
one if at some integer time $0\le t<n$ the two tokens occupy the same site, and zero otherwise.
The probability below is the area of that event in the unit square. For $n=0$ the time set is
empty and the event has probability zero.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), §§3.3.1–2, pp. 63–65, for uniform independent parameters and the
finite-horizon payoff. The product measure on half-open intervals, wrap convention and
empty-cycle extension are defined here. -/
noncomputable def coincidenceProbability (n : ℕ) (R : Fin n → Fin n) : ℝ :=
  law.real {w | ∃ t : Fin n, site n t.val w = (R t).val}

/-- **Random speed guarantees inverse-logarithmic collision probability.**
For an integer $n\ge2$ and every fixed sequence of $n$ sites on the $n$-cycle, an independent
uniform speed and initial phase give the bounded-step token a coincidence probability of at
least $1/(50\log n)$ before time $n$. The logarithm is natural. The bound is uniform over all
sequences of the other token, which may jump between arbitrary sites.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), §3.3.2, Proposition 3.3.2, pp. 64–65, states the bound up to a
positive constant. The precise bound with $50$, natural logarithm and $n\ge2$, under the
half-open wrap convention, is proved here. -/
theorem random_speed_lower_bound (n : ℕ) (hn : 2 ≤ n) (R : Fin n → Fin n) :
    1 / (50 * Real.log n) ≤ coincidenceProbability n R := by
  classical
  have pos : 0 < n := by omega
  let R' (t : ℕ) := R ⟨t % n, Nat.mod_lt _ pos⟩
  let A (t : Fin n) := hit n t.val (R t).val
  have hA (t : Fin n) : MeasurableSet (A t) := measurable_hit ..
  have cs := sq_integral_le_integral_sq_mul_measureReal_pos (μ := law) (X := count A)
    (ae_of_all _ (fun _ => sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _))
    (memLp_count A hA)
  have mean : (∫ w, count A w ∂law) = 1 := by
    rw [integral_count A hA]; simp [expectedCount, A, single, Nat.ne_of_gt pos]
  have sqb : (∫ w, (count A w) ^ 2 ∂law) ≤ 1 + 16 * (harmonic n : ℝ) := by
    rw [show (fun w => (count A w) ^ 2) = (count A) ^ 2 by rfl, integral_count_sq A hA]
    have h := square_bound pos R'
    rw [← Fin.sum_univ_eq_sum_range] at h
    simp_rw [← Fin.sum_univ_eq_sum_range] at h
    simpa only [A, R', Nat.mod_eq_of_lt (Fin.is_lt _), Fin.eta] using h
  have ev : law.real {w | 0 < count A w} = coincidenceProbability n R := by
    apply measureReal_congr
    have support : ∀ᵐ w ∂law, w.1 ∈ Set.Ico (0 : ℝ) 1 ∧ w.2 ∈ Set.Ico (0 : ℝ) 1 := by
      apply (Measure.ae_prod_iff_ae_ae ((measurableSet_Ico.preimage measurable_fst).inter
        (measurableSet_Ico.preimage measurable_snd))).2
      filter_upwards [ae_restrict_mem measurableSet_Ico] with b hb
      filter_upwards [ae_restrict_mem measurableSet_Ico] with a ha; exact ⟨hb, ha⟩
    filter_upwards [support] with w hw
    change (0 < ∑ t, (A t).indicator (fun _ => (1 : ℝ)) w) ↔ ∃ t, _
    simp only [sum_pos_iff_of_nonneg (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) w)]
    refine exists_congr fun t => ?_
    rw [← hit_iff t.isLt (R t) w hw.1 hw.2]; by_cases h : w ∈ A t <;> simp_all [Set.indicator, A]
  rw [mean, one_pow, ev] at cs
  have ppos : 0 ≤ coincidenceProbability n R := measureReal_nonneg
  have log2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have logn : 1 / 2 < Real.log n := by linarith [Real.log_two_gt_d9]
  apply (div_le_iff₀ (by positivity)).mpr
  have hh := harmonic_le_one_add_log n
  nlinarith [cs.trans (mul_le_mul_of_nonneg_right sqb ppos),
    mul_le_mul_of_nonneg_right (show 1 + 16 * (harmonic n : ℝ) ≤ 50 * Real.log n by linarith) ppos]

/-- **Guarantee against a mixed sequence.**
Let $n\ge2$ be an integer. Give each length-$n$ sequence $R$ of sites on the cycle a real
probability $q_R\ge0$, with total mass one. If the sequence is drawn independently of the
speed and initial phase, the expected coincidence payoff is at least $1/(50\log n)$.
No independence between different times of the sequence is required.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), §3.3.2, Proposition 3.3.2, pp. 64–65, for the order of the
random-speed guarantee. The independent finite-mixture statement, the range $n\ge2$ and
constant $50$ for the natural logarithm are proved here. -/
theorem mixed_lower_bound {n : ℕ} (hn : 2 ≤ n) (q : (Fin n → Fin n) → ℝ)
    (nonneg : ∀ r, 0 ≤ q r) (mass : ∑ r, q r = 1) :
    1 / (50 * Real.log n) ≤ ∑ r, q r * coincidenceProbability n r := by
  calc _ = ∑ r, q r * (1 / (50 * Real.log n)) := by rw [← sum_mul, mass, one_mul]
       _ ≤ _ := sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
         (random_speed_lower_bound n hn r) (nonneg r)

end MathlibExt.GameTheory.RandomSpeedCycle
