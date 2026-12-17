/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file (the statement signature) are adapted from:

`lean/ComparatorChallenges/ThreeStateTreeClauses.lean` (`openai/math`, lines 92–95 at
`3344da59991ed94f9ba711217b29c1d760badfa6`), project author: OpenAI.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The cited source file carries no separate copyright notice.
-/

module

public import MathlibExt.Probability.BranchingProcess.ThreeStateBroadcast
import MathlibExt.Probability.ProbabilityMassFunction.Expectation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reconstruction from unordered observations on the regular three-state tree

A normalized sum of boundary scores retains its root-dependent expectation and has uniformly
bounded second moment above the Kesten–Stigum threshold. Randomly extending each observed leaf
is a channel on multisets, so the posterior advantage cannot increase with depth.

Source: E. Mossel and Y. Peres, *Information flow on trees*, arXiv:math/0107033v1, §5,
Proposition 5.1 and the linear-estimator proof of Theorem 1.4.
-/

namespace ProbabilityTheory.ThreeStateBroadcast.RegularReconstruction

open ProbabilityTheory.ThreeStateBroadcast Filter Finset
open scoped ENNReal Topology

noncomputable section

private abbrev FS {α : Type*} (p : PMF α) := p.support.Finite
private abbrev mass {α : Type*} (p : PMF α) (x : α) := (p x).toReal
-- Each level has finite support, but all finite multisets together form an infinite type.
private abbrev avg {α : Type*} (p : PMF α) (f : α → ℝ) := @PMF.expect α ⊤ p f

private lemma fs_pure {α : Type*} (a : α) : FS (PMF.pure a) := by simp [FS]
private lemma fs_map {α β : Type*} {p : PMF α} (hp : FS p) (f : α → β) : FS (p.map f) := by
  rw [FS, PMF.support_map]; exact hp.image f
private lemma fs_bind {α β : Type*} {p : PMF α} {K : α → PMF β} (hp : FS p) (hK : ∀ a, FS (K a)) :
    FS (p.bind K) := by
  rw [FS, PMF.support_bind]; exact hp.biUnion fun a _ => hK a

private lemma avg_on {α : Type*} {p : PMF α} {S : Finset α} (hs : p.support ⊆ S) (f : α → ℝ) :
    avg p f = ∑ a ∈ S, mass p a * f a := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  exact PMF.expect_eq_sum_of_finite_support S (fun a ha => (p.apply_eq_zero_iff _).mpr
    (fun h => ha (hs h))) f

private lemma avg_const {α : Type*} (p : PMF α) (r : ℝ) : avg p (fun _ => r) = r := by
  let _ : MeasurableSpace α := ⊤
  simp [avg, PMF.expect]
private lemma avg_pure {α : Type*} (a : α) (f : α → ℝ) : avg (PMF.pure a) f = f a := by
  classical
  rw [avg_on (S := {a}) (by simp [PMF.support_pure])]; simp [mass]

private lemma avg_add {α : Type*} {p : PMF α} (hp : FS p) (f g : α → ℝ) :
    avg p (fun x => f x + g x) = avg p f + avg p g := by
  classical
  have hs : p.support ⊆ hp.toFinset := by simp
  simp only [avg_on hs, mul_add, sum_add_distrib]

private lemma avg_scale {α : Type*} (p : PMF α) (c : ℝ) (f : α → ℝ) :
    avg p (fun x => c * f x) = c * avg p f := by
  let _ : MeasurableSpace α := ⊤
  exact MeasureTheory.integral_const_mul c f

private lemma avg_mono {α : Type*} {p : PMF α} (hp : FS p) {f g : α → ℝ}
    (le : ∀ x, f x ≤ g x) : avg p f ≤ avg p g := by
  classical
  have hs : p.support ⊆ hp.toFinset := by simp
  rw [avg_on hs, avg_on hs]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le a) ENNReal.toReal_nonneg

private lemma avg_bind {α β : Type*} {p : PMF α} (hp : FS p) {K : α → PMF β} (hK : ∀ a, FS (K a))
    (f : β → ℝ) : avg (p.bind K) f = avg p (fun a => avg (K a) f) := by
  classical
  let A := hp.toFinset
  let B := A.biUnion fun a => (hK a).toFinset
  have ha : p.support ⊆ A := by simp [A]
  have hb (a) (h : a ∈ A) : (K a).support ⊆ B := by
    intro y hy; exact mem_biUnion.mpr ⟨a, h, (hK a).mem_toFinset.mpr hy⟩
  have hout : (p.bind K).support ⊆ B := by
    intro y hy; obtain ⟨a, h, hy⟩ := (PMF.mem_support_bind_iff ..).mp hy; exact hb a (ha h) hy
  have form (y) : mass (p.bind K) y = ∑ a ∈ A, mass p a * mass (K a) y := by
    rw [mass, PMF.bind_apply, tsum_eq_sum (s := A) (fun a h => by
      rw [(p.apply_eq_zero_iff _).mpr (fun ha' => h (ha ha')), zero_mul]), ENNReal.toReal_sum]
    · simp [mass, ENNReal.toReal_mul]
    · intro a _; exact ENNReal.mul_ne_top (p.apply_ne_top _) ((K a).apply_ne_top _)
  rw [avg_on hout, avg_on ha]; simp_rw [form, sum_mul]; rw [sum_comm]
  apply sum_congr rfl; intro a h; rw [avg_on (hb a h), mul_sum]
  apply sum_congr rfl; intro y _; ring

private lemma avg_map {α β : Type*} {p : PMF α} (hp : FS p) (g : α → β) (f : β → ℝ) :
    avg (p.map g) f = avg p (fun a => f (g a)) := by
  rw [← PMF.bind_pure_comp]; change avg (p.bind (fun a => PMF.pure (g a))) f = _
  rw [avg_bind hp (fun a => fs_pure (g a))]; simp only [avg_pure]

private lemma fs_iid {α : Type*} {p : PMF α} (hp : FS p) (n : ℕ) : FS (iidMultiset p n) := by
  induction n with
  | zero => rw [iidMultiset_zero]; exact fs_pure _
  | succ n ih => rw [iidMultiset_succ]; exact fs_bind hp fun a => fs_map ih _

private abbrev base (b : ℕ) (lam : ℝ) (h : Admissible lam) := observationLaw lam h (PMF.pure b)
private lemma base_step (b : ℕ) (lam : ℝ) (h : Admissible lam) (n : ℕ) (i : Spin) :
    base b lam h (n + 1) i = (iidMultiset ((channel lam h i).bind (base b lam h n)) b).map
      (Observation.node n) := by rw [base, observationLaw_succ, PMF.pure_bind]
private lemma fs_base (b : ℕ) (lam : ℝ) (h : Admissible lam) (n : ℕ) (i : Spin) :
    FS (base b lam h n i) := by
  induction n generalizing i with
  | zero => rw [base, observationLaw_zero]; exact fs_pure _
  | succ n ih => rw [base_step]; exact fs_map (fs_iid (fs_bind (Set.toFinite _) ih) _) _

-- Lift a channel to an unordered collection by sampling independently for every entry.
private def insertLaw {α β : Type*} (K : α → PMF β) (a : α) (q : PMF (Multiset β)) :=
  (K a).bind fun x => q.map (Multiset.cons x)

private instance {α β : Type*} (K : α → PMF β) : LeftCommutative (insertLaw K) where
  left_comm a b q := by
    simp only [insertLaw, PMF.map_bind, PMF.map_comp]
    rw [PMF.bind_comm (K a) (K b)]
    congr 1; funext y; congr 1; funext x
    congr 1; funext m; exact Multiset.cons_swap ..

private def liftLaw {α β : Type*} (K : α → PMF β) (m : Multiset α) :=
  m.foldr (insertLaw K) (PMF.pure 0)

private lemma lift_finite {α β : Type*} {K : α → PMF β} (hf : ∀ a, FS (K a)) (m : Multiset α) :
    FS (liftLaw K m) := by
  induction m using Multiset.induction_on with
  | empty => rw [liftLaw, Multiset.foldr_zero]; exact fs_pure _
  | cons a m ih =>
    rw [liftLaw, Multiset.foldr_cons, insertLaw]
    exact fs_bind (hf a) fun _ => fs_map ih _

private lemma lift_iid {α β : Type*} (K : α → PMF β) (p : PMF α) (b : ℕ) :
    (iidMultiset p b).bind (liftLaw K) = iidMultiset (p.bind K) b := by
  induction b with
  | zero => simp [liftLaw]
  | succ b ih =>
    rw [iidMultiset_succ, iidMultiset_succ, PMF.bind_bind, PMF.bind_bind]
    congr 1; funext a
    rw [PMF.bind_map]; change ((iidMultiset p b).bind fun m => liftLaw K (a ::ₘ m)) = _
    simp only [liftLaw, Multiset.foldr_cons, insertLaw]; rw [PMF.bind_comm]
    congr 1; funext x
    rw [← ih, PMF.map_bind]; rfl

private def extend (b : ℕ) (lam : ℝ) (h : Admissible lam) :
    (n : ℕ) → Observation n → PMF (Observation (n + 1))
  | 0, o => base b lam h 1 (Observation.leaf.symm o)
  | n + 1, o =>
    (liftLaw (extend b lam h n) ((Observation.node n).symm o)).map (Observation.node (n + 1))

private lemma extend_fs (b : ℕ) (lam : ℝ) (h : Admissible lam) (n : ℕ) (o : Observation n) :
    FS (extend b lam h n o) := by
  induction n with
  | zero => exact fs_base ..
  | succ n ih => rw [extend]; exact fs_map (lift_finite ih _) _

private lemma extend_eq (b : ℕ) (lam : ℝ) (h : Admissible lam) (n : ℕ) (i : Spin) :
    (base b lam h n i).bind (extend b lam h n) = base b lam h (n + 1) i := by
  induction n generalizing i with
  | zero => rw [base, observationLaw_zero, PMF.pure_bind, extend, Equiv.symm_apply_apply]
  | succ n ih =>
    rw [base_step b lam h n, PMF.bind_map]
    simp only [Function.comp_def, extend, Equiv.symm_apply_apply]
    rw [← PMF.map_bind, lift_iid, PMF.bind_bind, base_step b lam h (n + 1)]
    simp only [ih]

variable {α β : Type*}

private lemma contrib (L : Spin → PMF α) (o : α) : tvContribution L o =
    (∑ i, |mass (L i) o - mass (marginal L) o|) / 6 := by
  have eq (i : Spin) := congrArg ENNReal.toReal (posterior_mul_marginal L o i)
  simp only [joint_apply, uniformSpin_apply, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)] at eq
  rw [tvContribution_eq]
  simp only [uniformSpin_apply, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have term (i : Spin) : 3 * (marginal L o).toReal * |(posterior L o i).toReal - 1 / 3| =
      |mass (L i) o - mass (marginal L) o| := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ 3 * (marginal L o).toReal), ← abs_mul]
    congr 1; dsimp [mass]; linarith only [eq i]
  simp only [← term, ← mul_sum]; ring

private def evalTest (L : Spin → PMF α) (f : Spin → α → ℝ) :=
  (∑ i, (avg (L i) (f i) - avg (marginal L) (f i))) / 6

private lemma marginal_bind (L : Spin → PMF α) : marginal L = uniformSpin.bind L := by
  ext x; rw [marginal_apply, PMF.bind_apply, tsum_fintype]

-- The dual characterization is over tests depending on both the spin and observation.
-- The sign of the pointwise discrepancy realizes equality.
private lemma test_formula (L : Spin → PMF α) (hL : ∀ i, FS (L i)) :
    (∀ f : Spin → α → ℝ, (∀ i x, |f i x| ≤ 1) → evalTest L f ≤ expectedTV L) ∧
    ∃ f : Spin → α → ℝ, (∀ i x, |f i x| ≤ 1) ∧ expectedTV L = evalTest L f := by
  classical
  let S := univ.biUnion fun i => (hL i).toFinset
  have contains (i) : (L i).support ⊆ S := fun x h =>
    mem_biUnion.mpr ⟨i, mem_univ _, (hL i).mem_toFinset.mpr h⟩
  have marg : (marginal L).support ⊆ S := by
    intro x hx; rw [marginal_bind, PMF.support_bind] at hx
    obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp hx; exact contains i hi
  let v (i : Spin) (x : α) := mass (L i) x - mass (marginal L) x
  have tv : expectedTV L = (∑ i, ∑ x ∈ S, |v i x|) / 6 := by
    rw [expectedTV_eq_tsum, tsum_eq_sum (s := S) (fun x hx =>
      tvContribution_of_marginal_eq_zero _ ((PMF.apply_eq_zero_iff ..).mpr (fun h => hx (marg h))))]
    simp only [contrib, ← sum_div]; rw [sum_comm]
  have val (f : Spin → α → ℝ) : evalTest L f = (∑ i, ∑ x ∈ S, v i x * f i x) / 6 := by
    unfold evalTest; congr 1; apply sum_congr rfl; intro i _
    rw [avg_on (contains i), avg_on marg, ← sum_sub_distrib]; simp only [v, sub_mul]
  constructor
  · intro f hf; rw [tv, val]; gcongr with i _ x _
    calc _ ≤ |v i x * f i x| := le_abs_self _
         _ ≤ _ := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hf i x)
  · let f (i : Spin) (x : α) : ℝ := if 0 ≤ v i x then 1 else -1
    refine ⟨f, fun i x => by dsimp [f]; split <;> norm_num, ?_⟩
    rw [tv, val]; congr 1; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro x _
    dsimp only [f]; split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring

private lemma data_processing (L : Spin → PMF α) (hf : ∀ i, FS (L i))
    (K : α → PMF β) (hK : ∀ x, FS (K x)) : expectedTV (fun i => (L i).bind K) ≤ expectedTV L := by
  obtain ⟨f, bounded, exactness⟩ := (test_formula _ (fun i => fs_bind (hf i) hK)).2
  let g (i : Spin) (x : α) := avg (K x) (f i)
  have hg (i x) : |g i x| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · exact (avg_const (K x) (-1)) ▸ avg_mono (hK x) (fun y => (abs_le.mp (bounded i y)).1)
    · exact (avg_mono (hK x) (fun y => (abs_le.mp (bounded i y)).2)).trans_eq (avg_const _ _)
  rw [exactness]; apply le_trans _ ((test_formula L hf).1 g hg); apply le_of_eq
  have mix : marginal (fun i => (L i).bind K) = (marginal L).bind K := by
    rw [marginal_bind, marginal_bind L, PMF.bind_bind]
  have hm : FS (marginal L) := (marginal_bind L) ▸ fs_bind (Set.toFinite _) hf
  simp only [evalTest, mix, avg_bind (hf _) hK, avg_bind hm hK, g]

private lemma decreasing (b : ℕ) (lam : ℝ) (h : Admissible lam) :
    Antitone (advantage lam h (PMF.pure b)) := by
  apply antitone_nat_of_succ_le; intro n
  simp only [advantage_eq_expectedTV]
  change expectedTV (base b lam h (n + 1)) ≤ expectedTV (base b lam h n)
  have eq : base b lam h (n + 1) = fun i => (base b lam h n i).bind (extend b lam h n) :=
    funext fun i => (extend_eq b lam h n i).symm
  rw [eq]; exact data_processing _ (fs_base b lam h n) _ (extend_fs b lam h n)

private def leafScore (i : Spin) : ℝ := if i = 0 then 2 else -1

private lemma eigen (lam : ℝ) (h : Admissible lam) (i : Spin) :
    avg (channel lam h i) leafScore = lam * leafScore i := by
  have hs : (channel lam h i).support ⊆ (univ : Finset Spin) := by simp
  rw [avg_on hs]
  simp only [mass, channel_apply, ENNReal.toReal_ofReal (channelWeight_nonneg h _ _)]
  fin_cases i <;> norm_num [Fin.sum_univ_three, channelWeight_eq, leafScore] <;> ring

private def sumScore (f : α → ℝ) (s : Multiset α) : ℝ := (s.map f).sum

-- The cross term in the second moment factors because the new draw is independent
-- of the preceding multiset. No order of the children is used by the statistic.
private lemma iid_moments {p : PMF α} (hp : FS p) (f : α → ℝ) (r : ℕ) :
    avg (iidMultiset p r) (sumScore f) = r * avg p f ∧
    avg (iidMultiset p r) (fun s => sumScore f s ^ 2) =
      r * avg p (fun x => f x ^ 2) + (r : ℝ) * (r - 1 : ℝ) * (avg p f) ^ 2 := by
  induction r with
  | zero => simp [iidMultiset_zero, avg_pure, sumScore]
  | succ r ih =>
    let q := iidMultiset p r
    have hq : FS q := fs_iid hp r
    have hmaps (x) : FS (q.map (Multiset.cons x)) := fs_map hq _
    have add (x) (s : Multiset α) : sumScore f (x ::ₘ s) = f x + sumScore f s := by simp [sumScore]
    constructor
    · rw [iidMultiset_succ, avg_bind hp hmaps]
      simp_rw [avg_map hq, add, avg_add hq, avg_const, avg_add hp, avg_const]
      change avg p f + avg (iidMultiset p r) (sumScore f) = _
      rw [ih.1]; push_cast; ring
    · rw [iidMultiset_succ, avg_bind hp hmaps]
      have each (x) : avg (q.map (Multiset.cons x)) (fun s => sumScore f s ^ 2) =
          f x ^ 2 + (2 * (avg q (sumScore f))) * f x + avg q (fun s => sumScore f s ^ 2) := by
        rw [avg_map hq]
        simp_rw [add,
          show ∀ y z : ℝ, (y + z) ^ 2 = (y ^ 2 + (2 * y) * z) + z ^ 2 by intros; ring,
          avg_add hq, avg_const, avg_scale]; ring
      simp_rw [each, avg_add hp, avg_const, avg_scale]
      dsimp only [q]; rw [ih.1, ih.2]; push_cast; ring

private def statistic (b : ℕ) (lam : ℝ) : (n : ℕ) → Observation n → ℝ
  | 0, o => leafScore (Observation.leaf.symm o)
  | n + 1, o => ((b : ℝ) * lam)⁻¹ * sumScore (statistic b lam n) ((Observation.node n).symm o)

private lemma moments (b : ℕ) (lam : ℝ) (h : Admissible lam) (ks : 1 < (b : ℝ) * lam ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ n i,
      avg (base b lam h n i) (statistic b lam n) = leafScore i ∧
      avg (base b lam h n i) (fun o => statistic b lam n o ^ 2) ≤ C := by
  -- The bound C is chosen so that C/d + 4 = C, where d is the squared signal growth.
  let d := (b : ℝ) * lam ^ 2
  have pos : 0 < d - 1 := sub_pos.mpr ks
  let C := 4 * d / (d - 1)
  have balance : C * (d - 1) = 4 * d := div_mul_cancel₀ _ pos.ne'
  have cp : 4 ≤ C := by
    dsimp only [C]; apply (le_div_iff₀ pos).mpr; linarith
  have bp : 0 < (b : ℝ) := by
    by_contra! hn
    have zero := le_antisymm hn (Nat.cast_nonneg b); rw [zero, zero_mul] at ks; norm_num at ks
  have lp : lam ≠ 0 := by rintro rfl; norm_num at ks
  have normNe := mul_ne_zero bp.ne' lp
  have one : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from Nat.cast_pos.mp bp)
  have bound (i) : leafScore i ^ 2 ≤ 4 := by unfold leafScore; split <;> norm_num
  refine ⟨C, by linarith, ?_⟩
  intro n; induction n with
  | zero =>
    intro i
    simp only [base, observationLaw_zero, avg_pure, statistic, Equiv.symm_apply_apply]
    exact ⟨trivial, (bound i).trans cp⟩
  | succ n ih =>
    intro i
    let Y := statistic b lam n
    let p := (channel lam h i).bind (base b lam h n)
    have fin := fs_base b lam h n
    have cf : FS (channel lam h i) := Set.toFinite _
    have pf : FS p := fs_bind cf fin
    have mean : avg p Y = lam * leafScore i := by
      dsimp only [p, Y]; rw [avg_bind cf fin]; simp_rw [fun j => (ih j).1]; exact eigen ..
    have second : avg p (fun x => Y x ^ 2) ≤ C := by
      dsimp only [p]; rw [avg_bind cf fin]
      exact (avg_mono cf (fun j => (ih j).2)).trans_eq (avg_const _ C)
    obtain ⟨m1, m2⟩ := iid_moments pf Y b
    change avg (base b lam h (n + 1) i) _ = _ ∧ avg (base b lam h (n + 1) i) _ ≤ _
    rw [base_step]
    change avg ((iidMultiset p b).map (Observation.node n)) _ = _ ∧
      avg ((iidMultiset p b).map (Observation.node n)) _ ≤ _
    simp only [avg_map (fs_iid pf b), statistic, Equiv.symm_apply_apply]
    constructor
    · change avg (iidMultiset p b) (fun s => ((b : ℝ) * lam)⁻¹ * sumScore Y s) = _
      rw [avg_scale, m1, mean]; field_simp
    · change avg (iidMultiset p b) (fun s => (((b : ℝ) * lam)⁻¹ * sumScore Y s) ^ 2) ≤ _
      simp_rw [mul_pow, inv_pow, avg_scale, m2, mean, ← div_eq_inv_mul]
      apply (div_le_iff₀ (sq_pos_of_ne_zero normNe)).mpr
      have hb := mul_le_mul_of_nonneg_left second bp.le
      have hc := mul_le_mul_of_nonneg_left (bound i)
        (show 0 ≤ (b : ℝ) * ((b : ℝ) - 1) * lam ^ 2 by positivity)
      have eq := congrArg (fun x : ℝ => (b : ℝ) * x) balance
      dsimp only [d] at eq
      nlinarith only [hb, hc, eq, mul_nonneg bp.le (sq_nonneg lam)]

private lemma contrast (L : Spin → PMF α) (hf : ∀ i, FS (L i)) (u : α → ℝ) (hu : ∀ x, |u x| ≤ 1) :
    avg (L 0) u - avg (L 1) u ≤ 6 * expectedTV L := by
  let f (i : Spin) (x : α) := if i = 0 then u x else if i = 1 then -u x else 0
  have bounded (i x) : |f i x| ≤ 1 := by dsimp only [f]; split_ifs <;> simp [hu x]
  have le := (test_formula L hf).1 f bounded
  have neg (p : PMF α) : avg p (fun x => -u x) = -avg p u := by
    simpa only [neg_one_mul] using avg_scale p (-1) u
  simp only [evalTest, Fin.sum_univ_three, f] at le
  norm_num [neg, avg_const] at le; linarith

-- A bounded test extracted from the linear estimator. The tail cut costs at most
-- C/K in each conditional mean; this uses a second moment, not a bounded leaf sum.
private lemma positive_floor (b : ℕ) (lam : ℝ) (h : Admissible lam) (ks : 1 < (b : ℝ) * lam ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ advantage lam h (PMF.pure b) n := by
  obtain ⟨C, cp, mom⟩ := moments b lam h ks
  let K := 2 * C
  have kp : 0 < K := by dsimp [K]; positivity
  refine ⟨1 / (6 * K), by positivity, ?_⟩
  intro n
  let L := base b lam h n
  let Y := statistic b lam n
  let u (x) := if |Y x| ≤ K then Y x / K else 0
  have ub (x) : |u x| ≤ 1 := by
    dsimp only [u]; split_ifs with le
    · rw [abs_div, abs_of_pos kp]; exact (div_le_one kp).mpr le
    · norm_num
  have rem (x) : |Y x - K * u x| ≤ K⁻¹ * Y x ^ 2 := by
    dsimp only [u]; split_ifs with le
    · rw [show K * (Y x / K) = Y x by field_simp, sub_self, abs_zero]; positivity
    · rw [mul_zero, sub_zero, ← div_eq_inv_mul]; apply (le_div_iff₀ kp).mpr
      have := mul_le_mul_of_nonneg_left (le_of_not_ge le) (abs_nonneg (Y x))
      simpa only [← sq, sq_abs] using this
  have above (i : Spin) : avg (L i) Y ≤ K * avg (L i) u + K⁻¹ * C := by
    have step := avg_mono (fs_base b lam h n i) (f := Y) (g := fun x => K * u x + K⁻¹ * Y x ^ 2)
      (fun x => by have h := (abs_le.mp (rem x)).2; linarith)
    rw [avg_add (fs_base b lam h n i), avg_scale, avg_scale] at step
    exact step.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mom n i).2 (inv_nonneg.mpr kp.le)))
  have below (i : Spin) : K * avg (L i) u ≤ avg (L i) Y + K⁻¹ * C := by
    have step := avg_mono (fs_base b lam h n i) (f := fun x => K * u x)
      (g := fun x => Y x + K⁻¹ * Y x ^ 2)
      (fun x => by have h := (abs_le.mp (rem x)).1; linarith)
    rw [avg_scale, avg_add (fs_base b lam h n i), avg_scale] at step
    exact step.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mom n i).2 (inv_nonneg.mpr kp.le)))
  have first : avg (L 0) Y = 2 := (mom n 0).1.trans (by norm_num [leafScore])
  have other : avg (L 1) Y = -1 := (mom n 1).1.trans (by norm_num [leafScore])
  have err : K⁻¹ * C = 1 / 2 := by dsimp [K]; field_simp
  have a := above 0
  have z := below 1
  rw [first, err] at a; rw [other, err] at z
  rw [advantage_eq_expectedTV]; apply (div_le_iff₀ (by positivity : 0 < 6 * K)).mpr
  have sep := mul_le_mul_of_nonneg_left (contrast L (fs_base b lam h n) u ub) kp.le
  change 1 ≤ expectedTV L * (6 * K); linarith only [a, z, sep]

end
end ProbabilityTheory.ThreeStateBroadcast.RegularReconstruction

namespace WantedExt.Probability

open ProbabilityTheory.ThreeStateBroadcast Filter
open ProbabilityTheory.ThreeStateBroadcast.RegularReconstruction
open scoped Topology

/-- **Reconstruction above the Kesten–Stigum threshold on a regular tree.** Broadcast a uniform
root spin through the symmetric three-state channel of correlation $-1/2\le\lambda\le1$, with
exactly $b$ children per vertex. At depth zero observe the spin; at each higher depth observe the
unordered multiset of child observations. If $b\lambda^2>1$, the expected total variation of
the root posterior from the uniform prior converges to a strictly positive real number as depth
tends to infinity. Observations of zero marginal mass contribute zero.

Source: [ThreeStateTreeClauses.lean, lines 92–95][source], whose `Observation` and
`observationLaw` definitions give the recursive multiset observation convention; the
[scope document][scope] gives the threshold scope.

Source: E. Mossel and Y. Peres, *Information flow on trees*, §5, Proposition 5.1 and the
linear-estimator proof of Theorem 1.4 (https://arxiv.org/pdf/math/0107033v1). That proposition
uses the leaf census and pairwise distances of conditional laws; the recursive-multiset and
posterior formulation is derived here.

[source]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ThreeStateTreeClauses.lean#L92-L95
[scope]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/229.md -/
public theorem threeStateReconstruction_regularTree_aboveKestenStigum
    (b : ℕ) (lam : ℝ) (hlam : Admissible lam) (hKS : 1 < (b : ℝ) * lam ^ 2) :
    ∃ a : ℝ, 0 < a ∧
      Tendsto (fun ℓ : ℕ => advantage lam hlam (PMF.pure b) ℓ) atTop (𝓝 a) := by
  obtain ⟨c, hc, floor⟩ := positive_floor b lam hlam hKS
  exact ⟨_, hc.trans_le (le_ciInf floor), tendsto_atTop_ciInf (decreasing b lam hlam)
    ⟨c, fun _ ⟨n, e⟩ => e ▸ floor n⟩⟩

end WantedExt.Probability
