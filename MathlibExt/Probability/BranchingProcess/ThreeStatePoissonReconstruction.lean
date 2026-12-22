/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The statement adapts `OAI.ThreeState.TreeClauses.Tree.poisson_reconstructs_above_KS`
(binders and `Reconstructs` conclusion) from https://github.com/openai/math
(copyright holder and project author: OpenAI), licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The cited source file carries no separate copyright notice:
* `lean/ComparatorChallenges/ThreeStateTreeClauses.lean`, lines 96–99.
Pinned revision: 3344da59991ed94f9ba711217b29c1d760badfa6.
Adapted portions only.
-/

module

public import MathlibExt.Probability.BranchingProcess.ThreeStateBroadcast
import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Tactic

/-!
# Reconstruction above the Kesten–Stigum threshold

Expanding the leaves gives a stochastic degradation between successive observations.
A signed leaf census separates the root laws: after normalization its mean is the root
score and its second moment is bounded uniformly in the depth.
-/

noncomputable section

open Filter ProbabilityTheory ProbabilityTheory.ThreeStateBroadcast
open scoped BigOperators ENNReal NNReal Topology

namespace WantedExt.Probability

private def insertDraw {α β : Type*} (K : α → PMF β) (a : α) (p : PMF (Multiset β)) :=
  (K a).bind fun b ↦ p.map (Multiset.cons b)

private lemma insertDraw_swap {α β : Type*} (K : α → PMF β) (a a' : α)
    (p : PMF (Multiset β)) : insertDraw K a (insertDraw K a' p) =
      insertDraw K a' (insertDraw K a p) := by
  simp only [insertDraw, PMF.map_bind, PMF.map_comp]
  rw [PMF.bind_comm]
  congr 1
  funext x
  congr 1
  funext y
  congr 1
  funext m
  exact Multiset.cons_swap ..

private def expand {α β : Type*} (K : α → PMF β) (m : Multiset α) : PMF (Multiset β) :=
  Multiset.recOn m (PMF.pure 0) (fun a _ p ↦ insertDraw K a p)
    (fun a b _ p ↦ heq_of_eq (insertDraw_swap K a b p))

private lemma expand_cons {α β : Type*} (K : α → PMF β) (a : α) (m : Multiset α) :
    expand K (a ::ₘ m) = insertDraw K a (expand K m) := by
  simp [expand, Multiset.recOn_cons]

private lemma iid_expand {α β : Type*} (p : PMF α) (K : α → PMF β) (n : ℕ) :
    (iidMultiset p n).bind (expand K) = iidMultiset (p.bind K) n := by
  induction n with
  | zero => simp [expand, PMF.pure_bind]
  | succ n ih =>
    simp only [iidMultiset_succ, PMF.bind_bind, PMF.bind_map, Function.comp_def, expand_cons,
      insertDraw, ← ih, PMF.map_bind]
    congr 1
    funext a
    rw [PMF.bind_comm]

private def nextLevel (lam : ℝ) (hlam : Admissible lam) (p : PMF ℕ) :
    (h : ℕ) → Observation h → PMF (Observation (h + 1))
  | 0, x => observationLaw lam hlam p 1 (Observation.leaf.symm x)
  | h + 1, x => (expand (nextLevel lam hlam p h) ((Observation.node h).symm x)).map
      (Observation.node (h + 1))

private lemma level_bind (lam : ℝ) (hlam : Admissible lam) (p : PMF ℕ) (h : ℕ) (i : Spin) :
    (observationLaw lam hlam p h i).bind (nextLevel lam hlam p h) =
      observationLaw lam hlam p (h + 1) i := by
  induction h generalizing i with
  | zero => simp [nextLevel, PMF.pure_bind]
  | succ h ih =>
    conv_rhs => rw [observationLaw_succ]
    conv_lhs => rw [observationLaw_succ, PMF.bind_bind]
    congr 1
    funext n
    rw [PMF.bind_map]
    simp only [Function.comp_def, nextLevel, Equiv.symm_apply_apply]
    rw [← PMF.map_bind, iid_expand, PMF.bind_bind]
    simp only [ih]

private abbrev mass {α : Type*} (p : PMF α) (a : α) := (p a).toReal

private abbrev Average {α : Type*} (p : PMF α) (f : α → ℝ) (v : ℝ) :=
  HasSum (fun a ↦ mass p a * f a) v

private lemma average_const {α : Type*} (p : PMF α) (c : ℝ) : Average p (fun _ ↦ c) c := by
  have hs : HasSum (mass p) 1 := by
    apply (ENNReal.summable_toReal (f := fun a ↦ p a) (by simp [p.tsum_coe])).hasSum_iff.mpr
    rw [show (∑' a, mass p a) = (∑' a, p a).toReal from
      (ENNReal.tsum_toReal_eq fun a ↦ p.apply_ne_top a).symm, p.tsum_coe, ENNReal.toReal_one]
  simpa [Average] using hs.mul_right c

private lemma average_pure {α : Type*} (a : α) (f : α → ℝ) : Average (PMF.pure a) f (f a) := by
  classical
  unfold Average
  convert hasSum_ite_eq a (f a) using 1
  funext x
  by_cases hx : x = a <;> simp [mass, PMF.pure_apply, hx]

private lemma average_add {α : Type*} {p : PMF α} {f g : α → ℝ} {u v : ℝ}
    (hf : Average p f u) (hg : Average p g v) : Average p (fun a ↦ f a + g a) (u + v) := by
  simpa only [Average, mul_add] using hf.add hg

private lemma average_scale {α : Type*} {p : PMF α} {f : α → ℝ} {u : ℝ}
    (c : ℝ) (hf : Average p f u) : Average p (fun a ↦ f a * c) (u * c) := by
  simpa only [Average, mul_assoc] using hf.mul_right c

private lemma average_iff {α : Type*} (p : PMF α) {f : α → ℝ} {v : ℝ}
    (hf : ∀ a, 0 ≤ f a) (hv : 0 ≤ v) : Average p f v ↔
      ∑' a, p a * ENNReal.ofReal (f a) = ENNReal.ofReal v := by
  have ht (a : α) : p a * ENNReal.ofReal (f a) ≠ ⊤ :=
    ENNReal.mul_ne_top (p.apply_ne_top a) ENNReal.ofReal_ne_top
  have hr (a : α) : (p a * ENNReal.ofReal (f a)).toReal = mass p a * f a := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf a)]
  constructor
  · intro h
    calc
      _ = ∑' a, ENNReal.ofReal (mass p a * f a) := by
        congr 1; funext a; rw [← hr, ENNReal.ofReal_toReal (ht a)]
      _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ mul_nonneg ENNReal.toReal_nonneg
        (hf a)) h.summable, h.tsum_eq]
  · intro h
    have hs := ENNReal.summable_toReal (f := fun a ↦ p a * ENNReal.ofReal (f a)) (by
      rw [h]; exact ENNReal.ofReal_ne_top)
    have hv' := congrArg ENNReal.toReal h
    rw [ENNReal.tsum_toReal_eq ht, ENNReal.toReal_ofReal hv] at hv'
    simpa only [Average, hr] using (hs.hasSum_iff.mpr hv')

private lemma average_bind {α β : Type*} (p : PMF α) (K : α → PMF β) {f : β → ℝ}
    {g : α → ℝ} {v : ℝ} (hf : ∀ b, 0 ≤ f b) (hg : ∀ a, 0 ≤ g a) (hv : 0 ≤ v)
    (hk : ∀ a, Average (K a) f (g a)) (hp : Average p g v) : Average (p.bind K) f v := by
  rw [average_iff _ hf hv, ← (average_iff _ hg hv).mp hp]
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [tsum_comm]
  exact tsum_congr fun a ↦ by rw [ENNReal.tsum_mul_left, (average_iff _ hf (hg a)).mp (hk a)]

private lemma average_map {α β : Type*} (p : PMF α) (k : α → β) {f : β → ℝ} {v : ℝ}
    (hf : ∀ b, 0 ≤ f b) (hv : 0 ≤ v) (h : Average p (fun a ↦ f (k a)) v) :
    Average (p.map k) f v := by
  rw [← PMF.bind_pure_comp]
  exact average_bind _ _ hf (fun a ↦ hf _) hv (fun a ↦ average_pure _ _) h

private lemma average_nonneg {α : Type*} {p : PMF α} {f : α → ℝ} {v : ℝ}
    (h : Average p f v) (hf : ∀ a, 0 ≤ f a) : 0 ≤ v := by
  rw [← h.tsum_eq]
  exact tsum_nonneg fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hf a)

private lemma mix_nonneg {α β : Type*} (p : PMF α) (K : α → PMF β) {f : β → ℝ}
    {g : α → ℝ} {v : ℝ} (hf : ∀ b, 0 ≤ f b) (hk : ∀ a, Average (K a) f (g a))
    (hp : Average p g v) : Average (p.bind K) f v := by
  have hg a := average_nonneg (hk a) hf
  exact average_bind p K hf hg (average_nonneg hp hg) hk hp

-- Translated squares allow the tower rule to be used only on nonnegative functions.
private def Moments {α : Type*} (p : PMF α) (f : α → ℝ) (m s : ℝ) :=
  ∀ t : ℝ, Average p (fun a ↦ (t + f a) ^ 2) (t ^ 2 + 2 * t * m + s)

private lemma moments_sq {α : Type*} {p : PMF α} {f : α → ℝ} {m s : ℝ}
    (h : Moments p f m s) : Average p (fun a ↦ f a ^ 2) s := by simpa using h 0

private lemma moments_first {α : Type*} {p : PMF α} {f : α → ℝ} {m s : ℝ}
    (h : Moments p f m s) : Average p f m := by
  have e := average_scale (1 / 4) (average_add (h 1) (average_scale (-1) (h (-1))))
  convert e using 1 <;> first | (funext a; ring) | ring

private lemma poly_avg {α : Type*} {p : PMF α} {f : α → ℝ} {m s : ℝ}
    (h₁ : Average p f m) (h₂ : Average p (fun a ↦ f a ^ 2) s) (A B C : ℝ) :
    Average p (fun a ↦ A + f a * B + f a ^ 2 * C) (A + m * B + s * C) :=
  average_add (average_add (average_const p A) (average_scale B h₁)) (average_scale C h₂)

private lemma iid_moments {α : Type*} {p : PMF α} {f : α → ℝ} {m s : ℝ}
    (h : Moments p f m s) (n : ℕ) : Moments (iidMultiset p n)
      (fun l ↦ (l.map f).sum) (n * m) (n * s + n * (n - 1 : ℝ) * m ^ 2) := by
  induction n with
  | zero =>
    intro t
    simpa using average_pure (0 : Multiset α) (fun l ↦ (t + (l.map f).sum) ^ 2)
  | succ n ih =>
    intro t
    rw [iidMultiset_succ]
    let S := n * s + n * (n - 1 : ℝ) * m ^ 2
    apply mix_nonneg _ _ (fun _ ↦ sq_nonneg _) (g := fun a ↦
      (t + f a) ^ 2 + 2 * (t + f a) * (n * m) + S)
    · intro a
      have e := ih (t + f a)
      apply average_map _ _ (fun _ ↦ sq_nonneg _) (average_nonneg e (fun _ ↦ sq_nonneg _))
      simpa [add_assoc, S] using e
    · have e := poly_avg (moments_first h) (moments_sq h) (t ^ 2 + 2*t*(n*m) + S)
          (2*t + 2*(n*m)) 1
      convert e using 1 <;> first | (funext a; dsimp [S]; ring) | (push_cast; dsimp [S]; ring)

private lemma poisson_avgs (d : ℝ≥0) :
    Average (poissonOffspring d) (fun n ↦ (n : ℝ)) d ∧
    Average (poissonOffspring d) (fun n ↦ (n : ℝ) ^ 2) ((d : ℝ) + d ^ 2) := by
  have hp (n : ℕ) : mass (poissonOffspring d) n =
      Real.exp (-d) * (d : ℝ) ^ n / n.factorial := by
    simp only [mass, poissonOffspring_apply, ENNReal.toReal_ofReal (by positivity :
      0 ≤ Real.exp (-(d : ℝ)) * (d : ℝ) ^ n / n.factorial)]
  have one := integrable_natCast_poissonMeasure d
  have two := integrable_natCast_sq_poissonMeasure d
  constructor
  · unfold Average
    simp_rw [hp]
    have hs : Summable (fun n : ℕ ↦ Real.exp (-d) * (d : ℝ) ^ n / n.factorial * (n : ℝ)) := by
      simpa [smul_eq_mul] using integrable_poissonMeasure_iff.mp one
    apply hs.hasSum_iff.mpr
    simpa only [integral_poissonMeasure' one, smul_eq_mul] using integral_natCast_poissonMeasure d
  · unfold Average
    simp_rw [hp]
    have hs : Summable (fun n : ℕ ↦ Real.exp (-d) * (d : ℝ) ^ n / n.factorial * (n : ℝ)^2) := by
      simpa [smul_eq_mul] using integrable_poissonMeasure_iff.mp two
    apply hs.hasSum_iff.mpr
    simpa only [integral_poissonMeasure' two, smul_eq_mul] using
      integral_natCast_sq_poissonMeasure d

private lemma compound_moments {α : Type*} {p : PMF α} {f : α → ℝ} {m s : ℝ}
    (h : Moments p f m s) (d : ℝ≥0) : Moments ((poissonOffspring d).bind (iidMultiset p))
      (fun l ↦ (l.map f).sum) (d * m) (d * s + (d * m) ^ 2) := by
  intro t
  apply mix_nonneg _ _ (fun _ ↦ sq_nonneg _) (fun n ↦ iid_moments h n t)
  obtain ⟨hn, hn₂⟩ := poisson_avgs d
  have e := poly_avg hn hn₂ (t ^ 2) (2*t*m + s - m^2) (m^2)
  convert e using 1 <;> first | (funext n; ring) | ring

private def score (i : Spin) : ℝ := if i = 0 then 2 else -1

private lemma eigen (lam : ℝ) (hlam : Admissible lam) (i : Spin) :
    ∑ j, mass (channel lam hlam i) j * score j = lam * score i := by
  simp only [mass, channel_apply, ENNReal.toReal_ofReal (channelWeight_nonneg hlam _ _)]
  fin_cases i <;> norm_num [Fin.sum_univ_three, score, channelWeight_eq] <;> ring

private lemma norm_mass (p : PMF Spin) : ∑ j, mass p j = 1 := by
  simpa only [tsum_fintype, mul_one] using (average_const p 1).tsum_eq

private lemma spin_mix {α : Type*} (p : PMF Spin) (K : Spin → PMF α) {f : α → ℝ}
    {m s : Spin → ℝ} (h : ∀ i, Moments (K i) f (m i) (s i)) :
    Moments (p.bind K) f (∑ i, mass p i * m i) (∑ i, mass p i * s i) := by
  intro t
  apply mix_nonneg _ _ (fun _ ↦ sq_nonneg _) (fun i ↦ h i t)
  have e := hasSum_fintype (fun i : Spin ↦ mass p i * (t ^ 2 + 2 * t * m i + s i))
  apply e.summable.hasSum_iff.mpr
  rw [tsum_fintype]
  have hp := norm_mass p
  simp only [Fin.sum_univ_three] at hp ⊢
  linear_combination t ^ 2 * hp

private def census (r : ℝ) : (h : ℕ) → Observation h → ℝ
  | 0, x => score (Observation.leaf.symm x)
  | h + 1, x => ((((Observation.node h).symm x).map (census r h)).sum) / r

private lemma census_moments (d : ℝ≥0) (lam : ℝ) (hlam : Admissible lam)
    (hr : (d : ℝ) * lam ≠ 0) (B : ℝ) (hB : 4 ≤ B)
    (hstep : (d : ℝ) * B + 4 * ((d : ℝ) * lam) ^ 2 ≤ B * ((d : ℝ) * lam) ^ 2) (h : ℕ) :
    ∃ s : Spin → ℝ, (∀ i, s i ≤ B) ∧ ∀ i, Moments (observationLaw lam hlam (poissonOffspring d) h i)
      (census (d * lam) h) (score i) (s i) := by
  let r : ℝ := d * lam
  have hr' : r ≠ 0 := hr
  have hd : (d : ℝ) ≠ 0 := fun e ↦ hr (by rw [e, zero_mul])
  have hl : lam ≠ 0 := fun e ↦ hr (by rw [e, mul_zero])
  have hscore (i : Spin) : score i ^ 2 ≤ 4 := by unfold score; split <;> norm_num
  induction h with
  | zero =>
    refine ⟨fun i ↦ score i ^ 2, fun i ↦ (hscore i).trans hB, fun i t ↦ ?_⟩
    rw [observationLaw_zero]
    convert average_pure (Observation.leaf i) (fun x ↦ (t + census r 0 x) ^ 2) using 1
    simp [census]; ring
  | succ h ih =>
    obtain ⟨s, hs, hm⟩ := ih
    let S i := ∑ j, mass (channel lam hlam i) j * s j
    refine ⟨fun i ↦ ((d : ℝ) * S i + (r * score i) ^ 2) / r ^ 2, ?_, ?_⟩
    · intro i
      have hS : S i ≤ B := calc
        _ ≤ ∑ j, mass (channel lam hlam i) j * B := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hs j) ENNReal.toReal_nonneg
        _ = B := by rw [← Finset.sum_mul, norm_mass, one_mul]
      apply (div_le_iff₀ (sq_pos_of_ne_zero hr')).mpr
      calc
        _ ≤ (d : ℝ) * B + 4 * r ^ 2 := by
          rw [mul_pow, mul_comm (4 : ℝ)]
          gcongr
          exact hscore i
        _ ≤ _ := hstep
    · intro i t
      let p := (channel lam hlam i).bind (observationLaw lam hlam (poissonOffspring d) h)
      have hp : Moments p (census r h) (lam * score i) (S i) := by
        simpa only [eigen] using spin_mix (channel lam hlam i) _ hm
      have hc := compound_moments hp d (t*r)
      have hc' := average_scale (1 / r ^ 2) hc
      rw [observationLaw_succ, ← PMF.map_bind]
      apply average_map _ _ (fun _ ↦ sq_nonneg _) _
      · convert hc' using 1
        · funext l
          simp only [census, Equiv.symm_apply_apply]
          dsimp [r]
          field_simp [hd, hl]
        · dsimp [r]
          field_simp [hd, hl]
      · have e := average_nonneg hc (fun _ ↦ sq_nonneg _)
        have er := div_nonneg e (sq_nonneg r)
        convert er using 1
        dsimp [r]
        field_simp [hd, hl]

private lemma tv_formula {α : Type*} (law : Spin → PMF α) (o : α) :
    6 * tvContribution law o = ∑ i, |mass (law i) o - mass (marginal law) o| := by
  let q := mass (marginal law) o
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hu (i : Spin) : mass uniformSpin i = 1 / 3 := by
    simp only [mass, uniformSpin_apply, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1/3 : ℝ))]
  have hbayes (i : Spin) : mass (posterior law o) i * q = (1/3) * mass (law i) o := by
    change (posterior law o i).toReal * (marginal law o).toReal = _
    rw [← ENNReal.toReal_mul, posterior_mul_marginal, joint_apply, ENNReal.toReal_mul, ← hu]
  have hi (i : Spin) : |mass (law i) o - q| = 3 * (|(posterior law o i).toReal -
      (uniformSpin i).toReal| * q) := by
    rw [show mass (law i) o - q = 3 * ((mass (posterior law o) i - mass uniformSpin i) * q) by
      rw [hu, sub_mul, hbayes]; ring, abs_mul, abs_mul, abs_of_nonneg hq]
    norm_num [mass]
  change 6 * tvContribution law o = ∑ i, |mass (law i) o - q|
  simp_rw [hi]
  rw [← Finset.mul_sum, ← Finset.sum_mul, tvContribution_eq]
  dsimp [q, mass]
  ring

private lemma mass_bind_sum {α β : Type*} (p : PMF α) (K : α → PMF β) (b : β) :
    HasSum (fun a ↦ mass p a * mass (K a) b) (mass (p.bind K) b) := by
  have hf (a : α) := ENNReal.mul_ne_top (p.apply_ne_top a) ((K a).apply_ne_top b)
  have hs := ENNReal.summable_toReal (f := fun a ↦ p a * K a b) (by
    rw [← PMF.bind_apply]; exact (p.bind K).apply_ne_top b)
  simpa only [mass, PMF.bind_apply, ENNReal.tsum_toReal_eq hf, ENNReal.toReal_mul] using hs.hasSum

private lemma abs_mass_summable {α : Type*} (p q : PMF α) :
    Summable fun a ↦ |mass p a - mass q a| := by
  have hs (r : PMF α) : Summable (mass r) := by simpa using (average_const r 1).summable
  exact ((hs p).sub (hs q)).abs

private lemma l1_bind {α β : Type*} (p q : PMF α) (K : α → PMF β) :
    (∑' b, |mass (p.bind K) b - mass (q.bind K) b|) ≤ ∑' a, |mass p a - mass q a| := by
  let D (a : α) := |mass p a - mass q a|
  have hs (b : β) := (mass_bind_sum p K b).sub (mass_bind_sum q K b)
  have ha (b : β) : Summable (fun a ↦ D a * mass (K a) b) := by
    simpa only [D, ← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
      (hs b).summable.abs
  have row (b : β) : |mass (p.bind K) b - mass (q.bind K) b| ≤ ∑' a, D a * mass (K a) b := by
    rw [← (hs b).tsum_eq]
    simpa only [Real.norm_eq_abs, D, ← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      using (norm_tsum_le_tsum_norm (hs b).summable.norm)
  apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ abs_nonneg _)).mp
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) (abs_mass_summable _ _),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) (abs_mass_summable _ _)]
  calc
    _ ≤ ∑' b, ENNReal.ofReal (∑' a, D a * mass (K a) b) := tsum_le_tsum
      (fun b ↦ ENNReal.ofReal_le_ofReal (row b))
    _ = ∑' b, ∑' a, ENNReal.ofReal (D a) * K a b := by
      refine tsum_congr fun b ↦ ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun a ↦ mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
        (ha b)]
      exact tsum_congr fun a ↦ by rw [ENNReal.ofReal_mul (abs_nonneg _), mass,
        ENNReal.ofReal_toReal ((K a).apply_ne_top b)]
    _ = _ := by rw [tsum_comm]; simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, D]

private lemma expected_l1 {α : Type*} (law : Spin → PMF α) :
    6 * expectedTV law = ∑ i, ∑' o, |mass (law i) o - mass (marginal law) o| := by
  rw [expectedTV_eq_tsum, ← tsum_mul_left]
  simp_rw [tv_formula]
  exact Summable.tsum_finsetSum (fun i _ ↦ abs_mass_summable (law i) (marginal law))

private lemma marginal_bind {γ : Type*} (l : Spin → PMF γ) : marginal l = uniformSpin.bind l := by
  ext o
  rw [marginal_apply, PMF.bind_apply, tsum_fintype]

private lemma dpi {α β : Type*} (law : Spin → PMF α) (K : α → PMF β) :
    expectedTV (fun i ↦ (law i).bind K) ≤ expectedTV law := by
  have hq : marginal (fun i ↦ (law i).bind K) = (marginal law).bind K := by
    rw [marginal_bind, marginal_bind, PMF.bind_bind]
  have e : (∑ i, ∑' b, |mass ((law i).bind K) b - mass ((marginal law).bind K) b|) ≤
      ∑ i, ∑' a, |mass (law i) a - mass (marginal law) a| :=
    Finset.sum_le_sum fun i _ ↦ l1_bind (law i) (marginal law) K
  rw [← hq, ← expected_l1, ← expected_l1] at e
  linarith

private lemma antitone_adv (lam : ℝ) (hlam : Admissible lam) (p : PMF ℕ) :
    Antitone (advantage lam hlam p) := by
  apply antitone_nat_of_succ_le
  intro h
  simp only [advantage_eq_expectedTV]
  simpa only [level_bind] using dpi (observationLaw lam hlam p h) (nextLevel lam hlam p h)

private lemma pair_gap {α : Type*} (law : Spin → PMF α) (a : α) :
    |mass (law 0) a - mass (law 1) a| ≤ 6 * tvContribution law a := by
  rw [tv_formula, Fin.sum_univ_three]
  have e := abs_sub_le (mass (law 0) a) (mass (marginal law) a) (mass (law 1) a)
  rw [abs_sub_comm (mass (marginal law) a) (mass (law 1) a)] at e
  linarith [abs_nonneg (mass (law 2) a - mass (marginal law) a)]

private lemma quadratic_gap (p q x B : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    2 * B * ((p - q) * x) ≤ (p + q) * x ^ 2 + B ^ 2 * |p - q| := by
  rcases le_total q p with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (x-B)), mul_nonneg hq (sq_nonneg x)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (x+B)), mul_nonneg hp (sq_nonneg x)]

private lemma advantage_bound {α : Type*} (law : Spin → PMF α) {f : α → ℝ} {s : Spin → ℝ}
    (h : ∀ i, Moments (law i) f (score i) (s i)) {B : ℝ} (hB : 0 < B) (hs : ∀ i, s i ≤ B) :
    1 / (3 * B) ≤ expectedTV law := by
  have left := ((moments_first (h 0)).sub (moments_first (h 1))).mul_left (2*B)
  have right := ((moments_sq (h 0)).add (moments_sq (h 1))).add
    ((summable_tvContribution law).hasSum.mul_left (B^2*6))
  have bound := left.summable.tsum_le_tsum (g := fun a ↦
      (mass (law 0) a * f a ^ 2 + mass (law 1) a * f a ^ 2) + B^2*6*tvContribution law a)
    (fun a ↦ by
      have e := quadratic_gap (mass (law 0) a) (mass (law 1) a) (f a) B
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      nlinarith [mul_le_mul_of_nonneg_left (pair_gap law a) (sq_nonneg B)]) right.summable
  rw [left.tsum_eq, right.tsum_eq, ← expectedTV_eq_tsum] at bound
  norm_num [score] at bound
  apply (div_le_iff₀ (by positivity : 0 < 3 * B)).mpr
  by_contra! hlt
  nlinarith [hs 0, hs 1, mul_lt_mul_of_pos_left hlt hB]

/-- Above the Kesten–Stigum threshold `d * lam ^ 2 > 1` with `-1/2 ≤ lam ≤ 1`
(`Admissible lam`), the finite-depth reconstruction advantage for the three-state symmetric
channel with independent Poisson offspring of mean `d` converges to a strictly positive real
limit. The root is uniform, observations are recursive multisets, and the expected posterior
total-variation advantage averages over the joint tree and spin law, including extinct trees,
without conditioning on survival or a realized tree. Negative correlations down to
`lam = -1/2` are included.

Source: [Three-state tree clauses][clauses], lines 96–99, with the [scope of the
formalization][scope].
Background: Kesten and Stigum, *Additional limit theorems for indecomposable multidimensional
Galton–Watson processes* (1966), [doi:10.1214/aoms/1177699139][ks].

[clauses]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThreeStateTreeClauses.lean#L96-L99
[scope]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/229.md
[ks]: https://doi.org/10.1214/aoms/1177699139 -/
public theorem threeStatePoisson_reconstruction_above_kestenStigum
    (d : ℝ≥0) (lam : ℝ) (hlam : Admissible lam)
    (hKS : 1 < (d : ℝ) * lam ^ 2) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun h : ℕ ↦ advantage lam hlam (poissonOffspring d) h) atTop (𝓝 L) := by
  let k : ℝ := d * lam ^ 2
  have hk : 0 < k - 1 := sub_pos.mpr hKS
  let B := 4*k/(k-1)
  have hB : 4 ≤ B := (le_div_iff₀ hk).mpr (by linarith)
  have hB' : 0 < B := by linarith
  have hr : (d : ℝ) * lam ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp h with h | h <;> norm_num [h] at hKS
  have hstep : (d : ℝ) * B + 4 * ((d : ℝ) * lam) ^ 2 ≤ B * ((d : ℝ) * lam) ^ 2 := by
    apply le_of_eq
    dsimp [B, k]
    field_simp [ne_of_gt hk]
    ring
  have hb (n : ℕ) : 1 / (3 * B) ≤ advantage lam hlam (poissonOffspring d) n := by
    obtain ⟨s, hs, hm⟩ := census_moments d lam hlam hr B hB hstep n
    rw [advantage_eq_expectedTV]
    exact advantage_bound _ hm hB' hs
  have hm := antitone_adv lam hlam (poissonOffspring d)
  exact ⟨_, lt_of_lt_of_le (by positivity : 0 < 1 / (3 * B)) (le_ciInf hb),
    tendsto_atTop_ciInf hm ⟨_, Set.forall_mem_range.mpr hb⟩⟩

end WantedExt.Probability
