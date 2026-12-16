/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.IntegratedIntensityClock
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Tactic.Linarith

/-! # Uniqueness of time changes with common drivers -/

@[expose] public section

open Set Filter Topology
open scoped NNReal BigOperators

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

-- Take the infimum of disagreement times and use right continuity to exclude a new disagreement.
lemma eqOn_of_prefix_determines {E : Type*} [MetricSpace E] {T : ℝ≥0} {X Y : ℝ≥0 → E}
    (hX : IsRightContinuous X) (hY : IsRightContinuous Y) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ t ∈ Icc (0 : ℝ≥0) T, X t ≠ Y t → δ ≤ dist (X t) (Y t))
    (hprefix : ∀ t ∈ Icc (0 : ℝ≥0) T, EqOn X Y (Ioo 0 t) → X t = Y t) :
    EqOn X Y (Icc 0 T) := by
  by_contra hbad
  change ¬ ∀ t ∈ Icc (0 : ℝ≥0) T, X t = Y t at hbad
  push Not at hbad
  let A : Set ℝ≥0 := {t ∈ Icc 0 T | X t ≠ Y t}
  have hA : A.Nonempty := by
    obtain ⟨t, ht, hne⟩ := hbad
    exact ⟨t, ht, hne⟩
  let a := sInf A
  have hbound : BddBelow A := OrderBot.bddBelow A
  have haT : a ≤ T := by
    obtain ⟨t, ht⟩ := hA
    exact (csInf_le hbound ht).trans ht.1.2
  have ha : X a = Y a := by
    refine hprefix a ⟨zero_le, haT⟩ ?_
    intro t ht
    by_contra hne
    exact ht.2.not_ge (csInf_le hbound ⟨⟨ht.1.le, ht.2.le.trans haT⟩, hne⟩)
  have hd : IsRightContinuous (fun t ↦ dist (X t) (Y t)) :=
    hX.continuous_comp₂ (φ := dist) hY continuous_dist
  have hd' := isRightContinuous_iff_continuousWithinAt_Ici.mp hd a
  obtain ⟨ε, hε, hclose⟩ := Metric.continuousWithinAt_iff.mp hd' δ hδ
  let ε' : ℝ≥0 := ε.toNNReal
  have hepos : 0 < ε' := Real.toNNReal_pos.mpr hε
  obtain ⟨t, ht, hta⟩ := exists_lt_of_csInf_lt hA (lt_add_of_pos_right a hepos)
  have hat : a ≤ t := csInf_le hbound ht
  have hdist : dist t a < ε := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hat))]
    have h := NNReal.coe_lt_coe.mpr hta
    rw [NNReal.coe_add, Real.coe_toNNReal _ hε.le] at h
    linarith only [h]
  have hfinal := hclose hat hdist
  rw [ha, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hfinal
  exact (hsep t ht.1 ht.2).not_gt hfinal

-- Pathwise uniqueness under separated states. Two right-continuous solutions of the same reaction
-- time-change equation with the same initial state, rates, and counting drivers agree on the
-- whole interval if differing states of the two paths are separated by a positive distance.
--
-- Source: derived here since the integrated clocks at a first disagreement depend only on the
-- preceding open interval, and right continuity and separation rule out accumulating
-- disagreements.
theorem reaction_time_change_eqOn {ι E : Type*} [Fintype ι] [MetricSpace E] [AddCommMonoid E]
    (X Y : ℝ≥0 → E) (x₀ : E) (T : ℝ≥0) (N : ι → ℝ≥0 → ℕ)
    (rate : ι → E → ℝ≥0) (ζ : ι → E) (hRX : IsRightContinuous X) (hRY : IsRightContinuous Y)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ t ∈ Icc (0 : ℝ≥0) T, X t ≠ Y t → δ ≤ dist (X t) (Y t))
    (hX : ∀ t ∈ Icc 0 T, X t = x₀ + ∑ i, N i (intensityClock (rate i ∘ X) 0 t) • ζ i)
    (hY : ∀ t ∈ Icc 0 T, Y t = x₀ + ∑ i, N i (intensityClock (rate i ∘ Y) 0 t) • ζ i) :
    EqOn X Y (Icc 0 T) := by
  apply eqOn_of_prefix_determines hRX hRY hδ hsep
  intro t ht hpre
  have he (i : ι) : intensityClock (rate i ∘ X) 0 t = intensityClock (rate i ∘ Y) 0 t :=
    intensityClock_congr_Ioo ht.1 (fun v hv ↦ congrArg (rate i) (hpre hv))
  rw [hX t ht, hY t ht]
  simp only [he]

-- The integer lattice embeds additively in real vectors.
@[nolint docBlame] def integerVector (d : ℕ) : (Fin d → ℤ) →+ (Fin d → ℝ) where
  toFun x j := (x j : ℝ)
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp

lemma integerVector_eq_of_dist_lt_one {d : ℕ} {x y : Fin d → ℤ}
    (h : dist (integerVector d x) (integerVector d y) < 1) : x = y := by
  funext j
  by_contra hne
  have hc : (1 : ℤ) ≤ |x j - y j| := Int.one_le_abs (sub_ne_zero.mpr hne)
  have hd := (dist_pi_lt_iff zero_lt_one).mp h j
  change |((x j : ℤ) : ℝ) - ((y j : ℤ) : ℝ)| < 1 at hd
  have h' : (1 : ℝ) ≤ |((x j : ℤ) : ℝ) - ((y j : ℤ) : ℝ)| := by exact_mod_cast hc
  exact h'.not_gt hd

/-- **Pathwise uniqueness for integer reaction jumps.** Fix $T\geq 0$, an initial state
$x_0\in\mathbb Z^d$, and finitely many count paths $N_i:[0,\infty)\to\mathbb N$, rates
$r_i:\mathbb R^d\to[0,\infty)$, and jumps $\zeta_i\in\mathbb Z^d$. Suppose each of two
right-continuous real-vector paths $X,Y$ satisfies, for $U=X,Y$ and every $t\in[0,T]$,
$U(t)=x_0+\sum_iN_i(\int_{(0,t]}r_i(U(v))\,dv)\zeta_i$. Then $X=Y$ on $[0,T]$.
The clock integral is read as zero when the integrand is not Lebesgue integrable.

Source: derived here by pathwise uniqueness with the unit separation of the integer lattice. -/
theorem reaction_time_change_eqOn_integer {ι : Type*} [Fintype ι] {d : ℕ}
    (X Y : ℝ≥0 → Fin d → ℝ) (x₀ : Fin d → ℤ) (T : ℝ≥0) (N : ι → ℝ≥0 → ℕ)
    (rate : ι → (Fin d → ℝ) → ℝ≥0) (ζ : ι → Fin d → ℤ)
    (hRX : IsRightContinuous X) (hRY : IsRightContinuous Y)
    (hX : ∀ t ∈ Icc 0 T, X t = integerVector d x₀ +
      ∑ i, N i (intensityClock (rate i ∘ X) 0 t) • integerVector d (ζ i))
    (hY : ∀ t ∈ Icc 0 T, Y t = integerVector d x₀ +
      ∑ i, N i (intensityClock (rate i ∘ Y) 0 t) • integerVector d (ζ i)) :
    EqOn X Y (Icc 0 T) := by
  refine reaction_time_change_eqOn X Y (integerVector d x₀) T N rate (fun i ↦ integerVector d (ζ i))
    hRX hRY (δ := 1) zero_lt_one ?_ hX hY
  intro t ht hne
  have hstate (U : ℝ≥0 → Fin d → ℝ)
      (hU : U t = integerVector d x₀ +
        ∑ i, N i (intensityClock (rate i ∘ U) 0 t) • integerVector d (ζ i)) :
      ∃ x : Fin d → ℤ, integerVector d x = U t := by
    refine ⟨x₀ + ∑ i, N i (intensityClock (rate i ∘ U) 0 t) • ζ i, ?_⟩
    rw [hU, map_add, map_sum]
    simp only [map_nsmul]
  obtain ⟨x, hx⟩ := hstate X (hX t ht)
  obtain ⟨y, hy⟩ := hstate Y (hY t ht)
  by_contra! h
  rw [← hx, ← hy] at h
  have hxy := integerVector_eq_of_dist_lt_one h
  exact hne (hx.symm.trans ((congrArg (integerVector d) hxy).trans hy))

-- Subtracting the value at the cut restarts the counting driver at zero.
@[nolint docBlame] def shiftCount (N : ℝ≥0 → ℕ) (c : ℝ≥0) (v : ℝ≥0) : ℕ := N (c + v) - N c

/-- **Shifting the random time-change equation at a physical cut.** Let $E$ be a commutative
additive monoid, and let $X:[0,\infty)\to E$ with initial input $x_0\in E$. For a finite
family of nondecreasing counts $N_i:[0,\infty)\to\mathbb N$, rates $r_i:E\to[0,\infty)$,
and increments $\zeta_i\in E$, write $c_i(a,b)=\int_{(a,b]} r_i(X(v))\,dv$.
Suppose the rates along $X$ are Lebesgue integrable on $[0,t]$, where $0\leq s\leq t$.
If $X(u)=x_0+\sum_iN_i(c_i(0,u))\zeta_i$ at both $u=s$ and $u=t$, then
$X(t)=X(s)+\sum_i\widetilde N_i(c_i(s,t))\zeta_i$. Here
$\widetilde N_i(v)=N_i(c_i(0,s)+v)-N_i(c_i(0,s))$ with truncated count subtraction, and
multiplication by counts means repeated monoid addition.

Source: derived here from additivity of the intensity clocks. -/
theorem reaction_time_change_after_cut {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (X : ℝ≥0 → E) (x₀ : E) {s t : ℝ≥0} (hst : s ≤ t) (N : ι → ℝ≥0 → ℕ)
    (rate : ι → E → ℝ≥0) (ζ : ι → E) (hN : ∀ i, Monotone (N i))
    (hI : ∀ i, MeasureTheory.IntegrableOn (fun v : ℝ ↦ (rate i (X v.toNNReal) : ℝ))
      (Icc 0 (t : ℝ)))
    (hs : X s = x₀ + ∑ i, N i (intensityClock (rate i ∘ X) 0 s) • ζ i)
    (ht : X t = x₀ + ∑ i, N i (intensityClock (rate i ∘ X) 0 t) • ζ i) :
    X t = X s + ∑ i, shiftCount (N i) (intensityClock (rate i ∘ X) 0 s)
      (intensityClock (rate i ∘ X) s t) • ζ i := by
  have hn (i : ι) : N i (intensityClock (rate i ∘ X) 0 t) =
      N i (intensityClock (rate i ∘ X) 0 s) +
        shiftCount (N i) (intensityClock (rate i ∘ X) 0 s) (intensityClock (rate i ∘ X) s t) := by
    rw [← intensityClock_add_adjacent zero_le hst (hI i), shiftCount]
    exact (Nat.add_sub_of_le (hN i (le_add_of_nonneg_right zero_le))).symm
  rw [ht, hs, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hn, add_nsmul]

end ProbabilityTheory.ReactionTimeChange
