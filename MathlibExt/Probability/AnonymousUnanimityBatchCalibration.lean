/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Unknown batch length from positive and negative unanimity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent decision repetitions, pp. 22–23. Vadhan discusses repeated independent
decisions. Identification from unanimity and the interval-valued calibration criterion are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.AnonymousUnanimityBatchCalibration
open Set

/-- **Marginal probability recovered from an all-success probability.** For a positive
batch length the root of the recorded mass in the unit interval is the candidate single-trial
probability. No draw count other than positivity is presumed known.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent decision repetitions, pp. 22–23. Vadhan repeats independent randomized
decisions. This candidate inverse is used here. -/
noncomputable def root (n : ℕ) (a : ℝ) := a^((n:ℝ)⁻¹)

/-- **Joint calibration from success and failure unanimity bands.** In a positive
number of independent identical Bernoulli trials, suppose the two unanimity probabilities
are specified by closed subintervals of the unit interval. For a candidate length its
feasible biases form the stated interval of roots and reflected roots. Compatible positive
integer lengths have no gaps. With exact readings and an interior bias the length and bias
are both unique, whereas a deterministic bias gives the same readings at every positive length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent decision repetitions, pp. 22–23. Vadhan uses independent repetition to reduce
decision error. The inversion when the number of trials is unreported and its interval-data form
are proved here. -/
theorem calibrate (a b c d : ℝ) (ab : a ∈ Icc (0 : ℝ) b) (bu : b ≤ 1)
    (cd : c ∈ Icc (0 : ℝ) d) (du : d ≤ 1) :
    let fits := fun (n : ℕ) (p : ℝ) ↦ p∈Icc (0:ℝ) 1 ∧ p^n∈Icc a b ∧ (1-p)^n∈Icc c d
    (∀ n,0 < n → ∀ p,fits n p ↔ p∈Icc (max (root n a) (1-root n d))
      (min (root n b) (1-root n c))) ∧
      (∀ i j k,0 < i → i≤j → j≤k → (∃ p,fits i p) → (∃ p,fits k p) → ∃ p,fits j p) ∧
      (∀ i j : ℕ,0 < i → 0 < j → ∀ p ∈ Ioo (0:ℝ) 1,∀ q ∈ Icc (0:ℝ) 1,
        p^i=q^j → (1-p)^i=(1-q)^j → i=j ∧ p=q) ∧
      ∀ i j : ℕ,0 < i → 0 < j → ∀ p : ℝ,p=0 ∨ p=1 → p^i=p^j ∧ (1-p)^i=(1-p)^j := by
  intro fits
  have box {x : ℝ} (h : x∈Icc (0:ℝ) 1) (n : ℕ) (pn : 0 < n) : root n x∈Icc (0:ℝ) 1 := by
    exact ⟨Real.rpow_nonneg h.1 _,Real.rpow_le_one h.1 h.2 (by positivity)⟩
  have powR {x : ℝ} (nx : 0≤x) {n : ℕ} (pn : 0 < n) : (root n x)^n=x :=
    Real.rpow_inv_natCast_pow nx pn.ne'
  have mono {x : ℝ} (h : x∈Icc (0:ℝ) 1) {i j : ℕ} (pi : 0 < i) (le : i≤j) : root i x≤root j x := by
    by_cases eq : x=0; · simp [root,eq,pi.ne',(pi.trans_le le).ne']
    apply Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne h.1 (Ne.symm eq)) h.2
    exact inv_anti₀ (by exact_mod_cast pi) (by exact_mod_cast le)
  have same n (pn : 0 < n) {x y : ℝ} (nx : 0≤x) (le : x≤y) : root n x≤root n y :=
    Real.rpow_le_rpow nx le (by positivity)
  have ha : a∈Icc (0:ℝ) 1 := ⟨ab.1,ab.2.trans bu⟩; have hb : b∈Icc (0:ℝ) 1 := ⟨ab.1.trans ab.2,bu⟩
  have hc : c∈Icc (0:ℝ) 1 := ⟨cd.1,cd.2.trans du⟩; have hd : d∈Icc (0:ℝ) 1 := ⟨cd.1.trans cd.2,du⟩
  have characterize n (pn : 0 < n) p : fits n p ↔ p∈Icc (max (root n a) (1-root n d))
      (min (root n b) (1-root n c)) := by
    have test (x : ℝ) (hx : 0≤x) (y : ℝ) (hy : 0≤y) := pow_le_pow_iff_left₀ hx hy pn.ne'
    constructor
    · rintro ⟨hp,one,two⟩; refine ⟨max_le ?_ ?_,le_min ?_ ?_⟩
      · apply (test _ (box ha _ pn).1 _ hp.1).mp; rw [powR ha.1 pn]; exact one.1
      · have l := (test _ (sub_nonneg.mpr hp.2) _ (box hd _ pn).1).mp
          (by rw [powR hd.1 pn]; exact two.2)
        linarith
      · apply (test _ hp.1 _ (box hb _ pn).1).mp; rw [powR hb.1 pn]; exact one.2
      · have l := (test _ (box hc _ pn).1 _ (sub_nonneg.mpr hp.2)).mp
          (by rw [powR hc.1 pn]; exact two.1)
        linarith
    · rintro ⟨l,u⟩; have a1 := (max_le_iff.mp l).1; have d1 := (max_le_iff.mp l).2
      have b1 := (le_min_iff.mp u).1; have c1 := (le_min_iff.mp u).2
      have hp : p∈Icc (0:ℝ) 1 := ⟨(box ha _ pn).1.trans a1,b1.trans (box hb _ pn).2⟩
      refine ⟨hp,⟨?_,?_⟩,⟨?_,?_⟩⟩
      · rw [← powR ha.1 pn]; exact (test _ (box ha _ pn).1 _ hp.1).mpr a1
      · rw [← powR hb.1 pn]; exact (test _ hp.1 _ (box hb _ pn).1).mpr b1
      · rw [← powR hc.1 pn]
        exact (test _ (box hc _ pn).1 _ (sub_nonneg.mpr hp.2)).mpr (by linarith)
      · rw [← powR hd.1 pn]
        exact (test _ (sub_nonneg.mpr hp.2) _ (box hd _ pn).1).mpr (by linarith)
  refine ⟨characterize,?_,?_,?_⟩
  · intro i j k pi ij jk ⟨p,hp⟩ ⟨q,hq⟩; have pj := pi.trans_le ij; have pk := pj.trans_le jk
    obtain ⟨lp,up⟩ := (characterize _ pi p).mp hp; obtain ⟨lq,uq⟩ := (characterize _ pk q).mp hq
    apply Exists.intro (max (root j a) (1-root j d)); apply (characterize _ pj _).mpr
    refine ⟨le_rfl,max_le (le_min (same _ pj ha.1 ab.2) ?_)
      (le_min ?_ (by linarith only [same _ pj hc.1 cd.2]))⟩
    · linarith only [(max_le_iff.mp lq).1,(le_min_iff.mp uq).2,mono ha pj jk,mono hc pj jk]
    · linarith only [(max_le_iff.mp lp).2,(le_min_iff.mp up).1,mono hd pi ij,mono hb pi ij]
  · intro i j pi pj p hp q hq one two
    have strict {i j : ℕ} (lt : i < j) {r s : ℝ} (r0 : 0 < r) (r1 : r < 1) (s0 : 0≤s)
        (eq : r^i=s^j) : r < s := by
      by_contra! bad; have le := pow_le_pow_left₀ s0 bad j
      have less := pow_lt_pow_right_of_lt_one₀ r0 r1 lt; linarith only [le,less,eq]
    have q0 : 0 < q := by
      by_contra! z; have ez := le_antisymm z hq.1; rw [ez,zero_pow pj.ne'] at one
      linarith [pow_pos hp.1 i]
    have q1 : q < 1 := by
      by_contra! z; have ez := le_antisymm hq.2 z; rw [ez,sub_self,zero_pow pj.ne'] at two
      linarith [pow_pos (sub_pos.mpr hp.2) i]
    rcases lt_trichotomy i j with lt|e|gt
    · have l := strict lt hp.1 hp.2 hq.1 one
      have r := strict lt (sub_pos.mpr hp.2) (by linarith [hp.1]) (sub_nonneg.mpr hq.2) two
      linarith
    · subst j; exact ⟨rfl,(pow_left_inj₀ hp.1.le hq.1 pi.ne').mp one⟩
    · have l := strict gt q0 q1 hp.1.le one.symm
      have r := strict gt (sub_pos.mpr q1) (by linarith) (sub_pos.mpr hp.2).le two.symm; linarith
  · intro i j pi pj p h; rcases h with rfl|rfl <;> simp [zero_pow pi.ne',zero_pow pj.ne']

end MathlibExt.Probability.AnonymousUnanimityBatchCalibration
