/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import MathlibExt.InformationTheory.Pinsker
import MathlibExt.Probability.MarkovChain.InhomogeneousPathSums

open scoped BigOperators
open Real
open MathlibExt.InformationTheory.Pinsker (csiszar_kullback_pinsker_of_support)
open MathlibExt.Probability.InhomogeneousPathSums
  (pathWeight forwardVec sum_pathWeight_mul)

namespace InformationTheory.PooledMarkov

variable {A : Type*} [Fintype A] [DecidableEq A]

private abbrev Word (A : Type*) (n : ℕ) := Fin (n+1) → A

private def PositiveLaw {S : Type*} [Fintype S] (p : S → ℝ) : Prop :=
  (∀ s, 0 < p s) ∧ (∑ s, p s) = 1

private noncomputable def kl {S : Type*} [Fintype S] (p q : S → ℝ) : ℝ :=
  ∑ s, p s * log (p s / q s)

private abbrev model (n : ℕ) (μ : A → ℝ) (K : A → A → ℝ) : Word A n → ℝ :=
  pathWeight μ (fun _ => K) n

private def hist {S T : Type*} [Fintype S] [DecidableEq T]
    (p : S → ℝ) (f : S → T) (t : T) : ℝ :=
  ∑ s, if f s = t then p s else 0

private def initial {n : ℕ} (P : Word A n → ℝ) : A → ℝ := hist P (fun w => w 0)

private def count {n : ℕ} (P : Word A n → ℝ) (a b : A) : ℝ :=
  ∑ t : Fin n, hist P (fun w => (w t.castSucc, w t.succ)) (a,b)

private def visits {n : ℕ} (P : Word A n → ℝ) (a : A) : ℝ := ∑ b, count P a b

private noncomputable def fitted {n : ℕ} (P : Word A n → ℝ) (a b : A) : ℝ :=
  count P a b / visits P a

private lemma hist_eval {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
    (p : S → ℝ) (f : S → T) (g : T → ℝ) :
    ∑ t, hist p f t * g t = ∑ s, p s * g (f s) := by
  classical
  unfold hist
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => by simp [ite_mul]

private lemma hist_nn {S T : Type*} [Fintype S] [DecidableEq T]
    {p : S → ℝ} (hp : ∀ s, 0 ≤ p s) (f : S → T) (t : T) :
    0 ≤ hist p f t := by
  apply Finset.sum_nonneg
  intro s _
  split_ifs <;> first | exact hp s | exact le_rfl

private lemma hist_pos_at {S T : Type*} [Fintype S] [DecidableEq T]
    {p : S → ℝ} (hp : ∀ s, 0 < p s) (f : S → T) (s : S) :
    0 < hist p f (f s) := by
  classical
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun u => if f u = f s then p u else 0)
    (fun u _ => by split_ifs <;> first | exact (hp u).le | exact le_rfl)
    (Finset.mem_univ s)
  exact (hp s).trans_le (by simpa only [ite_true, hist] using h)

private lemma initial_law {n : ℕ} {P : Word A n → ℝ} (hP : PositiveLaw P) :
    PositiveLaw (initial P) := by
  constructor
  · intro a
    exact hist_pos_at hP.1 (fun w : Word A n => w 0) (fun _ => a)
  · simpa only [initial, mul_one, hP.2] using
      hist_eval P (fun w => w 0) (fun _ => (1:ℝ))

private lemma count_pos {n : ℕ} (hn : 0 < n) {P : Word A n → ℝ}
    (hP : PositiveLaw P) (a b : A) : 0 < count P a b := by
  classical
  let t : Fin n := ⟨0, hn⟩
  let w : Word A n := fun i => if i.val = 0 then a else b
  let f (j : Fin n) (v : Word A n) := (v j.castSucc, v j.succ)
  have hw : f t w = (a,b) := by simp [f, t, w]
  have hpos := hist_pos_at hP.1 (f t) w
  rw [hw] at hpos
  exact hpos.trans_le (Finset.single_le_sum (s := Finset.univ)
    (f := fun j => hist P (f j) (a,b))
    (fun j _ => hist_nn (fun v => (hP.1 v).le) _ _) (Finset.mem_univ t))

private lemma visits_pos {n : ℕ} (hn : 0 < n) {P : Word A n → ℝ}
    (hP : PositiveLaw P) (a : A) : 0 < visits P a :=
  (count_pos hn hP a a).trans_le (Finset.single_le_sum (s := Finset.univ)
    (f := count P a) (fun b _ => (count_pos hn hP a b).le) (Finset.mem_univ a))

private lemma fitted_law {n : ℕ} (hn : 0 < n) {P : Word A n → ℝ}
    (hP : PositiveLaw P) (a : A) : PositiveLaw (fitted P a) := by
  refine ⟨fun b => div_pos (count_pos hn hP a b) (visits_pos hn hP a), ?_⟩
  unfold fitted
  rw [← Finset.sum_div]
  exact div_self (visits_pos hn hP a).ne'

omit [DecidableEq A] in
private lemma model_law (n : ℕ) {μ : A → ℝ} {K : A → A → ℝ}
    (hμ : PositiveLaw μ) (hK : ∀ a, PositiveLaw (K a)) :
    PositiveLaw (model n μ K) := by
  classical
  constructor
  · intro w
    exact mul_pos (hμ.1 _) (Finset.prod_pos fun t _ => (hK _).1 _)
  · have hF (k : ℕ) : (∑ a, forwardVec μ (fun _ => K) k a) = 1 := by
      induction k with
      | zero => exact hμ.2
      | succ k ih =>
          change (∑ b, ∑ a, forwardVec μ (fun _ => K) k a * K a b) = 1
          rw [Finset.sum_comm]
          simpa only [← Finset.mul_sum, fun a => (hK a).2, mul_one] using ih
    simpa only [mul_one, hF] using
      sum_pathWeight_mul μ (fun _ => K) n (fun _ => (1:ℝ))

private lemma edge_eval {n : ℕ} (P : Word A n → ℝ) (g : A → A → ℝ) :
    (∑ w, P w * ∑ t : Fin n, g (w t.castSucc) (w t.succ)) =
      ∑ a, ∑ b, count P a b * g a b := by
  classical
  let f (t : Fin n) (w : Word A n) := (w t.castSucc, w t.succ)
  calc
    _ = ∑ t : Fin n, ∑ w, P w * g (f t w).1 (f t w).2 := by
      simp only [f, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ t : Fin n, ∑ e : A × A, hist P (f t) e * g e.1 e.2 :=
      Finset.sum_congr rfl fun t _ => (hist_eval P (f t) (fun e => g e.1 e.2)).symm
    _ = ∑ e : A × A, (∑ t : Fin n, hist P (f t) e) * g e.1 e.2 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

private lemma mean_log {n : ℕ} (P : Word A n → ℝ) {μ : A → ℝ} {K : A → A → ℝ}
    (hμ : PositiveLaw μ) (hK : ∀ a, PositiveLaw (K a)) :
    (∑ w, P w * log (model n μ K w)) =
      (∑ a, initial P a * log (μ a)) + ∑ a, ∑ b, count P a b * log (K a b) := by
  have hw (w : Word A n) : log (model n μ K w) =
      log (μ (w 0)) + ∑ t : Fin n, log (K (w t.castSucc) (w t.succ)) := by
    unfold model pathWeight
    rw [log_mul (hμ.1 _).ne' (Finset.prod_pos (fun t _ => (hK _).1 _)).ne',
      log_prod (fun t _ => ((hK _).1 _).ne')]
  simp_rw [hw, mul_add]
  rw [Finset.sum_add_distrib, edge_eval P (fun a b => log (K a b))]
  exact congrArg (fun z => z + ∑ a, ∑ b, count P a b * log (K a b))
    (hist_eval P (fun w => w 0) (fun a => log (μ a))).symm

private lemma kl_split {S : Type*} [Fintype S] {p q : S → ℝ}
    (hp : PositiveLaw p) (hq : PositiveLaw q) :
    kl p q = (∑ s, p s * log (p s)) - ∑ s, p s * log (q s) := by
  unfold kl
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by
    rw [log_div (hp.1 s).ne' (hq.1 s).ne', mul_sub]

private lemma kl_facts {S : Type*} [Fintype S] {p q : S → ℝ}
    (hp : PositiveLaw p) (hq : PositiveLaw q) :
    0 ≤ kl p q ∧ (kl p q = 0 ↔ p = q) := by
  classical
  have h := csiszar_kullback_pinsker_of_support p q
    (fun s => (hp.1 s).le) (fun s => (hq.1 s).le) hp.2 hq.2
    (fun s h0 => ((hq.1 s).ne' h0).elim)
  change (∑ s, |p s-q s|)^2 ≤ 2 * kl p q at h
  refine ⟨by linarith [sq_nonneg (∑ s, |p s-q s|)], ?_⟩
  constructor
  · intro he
    rw [he, mul_zero] at h
    have hs : (∑ s, |p s-q s|)^2 = 0 := le_antisymm h (sq_nonneg _)
    have hz : (∑ s, |p s-q s|) = 0 := by simpa using hs
    funext s
    have ha := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => abs_nonneg (p j-q j))).mp hz s (Finset.mem_univ s)
    exact sub_eq_zero.mp (abs_eq_zero.mp ha)
  · rintro rfl
    rw [kl_split hp hp, sub_self]

private theorem best_model {n : ℕ} (hn : 0 < n)
    (P : Word A n → ℝ) (hP : PositiveLaw P) :
    PositiveLaw (initial P) ∧ (∀ a, PositiveLaw (fitted P a)) ∧
    PositiveLaw (model n (initial P) (fitted P)) ∧
    ∀ (μ : A → ℝ) (K : A → A → ℝ), PositiveLaw μ →
      (∀ a, PositiveLaw (K a)) →
      PositiveLaw (model n μ K) ∧
      kl P (model n μ K) - kl P (model n (initial P) (fitted P)) =
        kl (initial P) μ + ∑ a, visits P a * kl (fitted P a) (K a) ∧
      kl P (model n (initial P) (fitted P)) ≤ kl P (model n μ K) ∧
      (kl P (model n μ K) = kl P (model n (initial P) (fitted P)) ↔
        μ = initial P ∧ K = fitted P) := by
  classical
  have hI := initial_law hP
  have hW := fitted_law hn hP
  have hbest := model_law n hI hW
  refine ⟨hI, hW, hbest, ?_⟩
  intro μ K hμ hK
  have hmodel := model_law n hμ hK
  have hm (a b : A) : visits P a * fitted P a b = count P a b := by
    unfold fitted
    field_simp [(visits_pos hn hP a).ne']
  have hrows : (∑ a, visits P a * kl (fitted P a) (K a)) =
      (∑ a, ∑ b, count P a b * log (fitted P a b)) -
        ∑ a, ∑ b, count P a b * log (K a b) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [kl_split (hW a) (hK a), mul_sub]
    simp only [Finset.mul_sum, ← mul_assoc, hm]
  have hid :
      kl P (model n μ K) - kl P (model n (initial P) (fitted P)) =
        kl (initial P) μ + ∑ a, visits P a * kl (fitted P a) (K a) := by
    rw [kl_split hP hmodel, kl_split hP hbest, kl_split hI hμ,
      mean_log P hμ hK, mean_log P hI hW, hrows]
    ring
  have hinit := kl_facts hI hμ
  have hterm (a : A) : 0 ≤ visits P a * kl (fitted P a) (K a) :=
    mul_nonneg (visits_pos hn hP a).le (kl_facts (hW a) (hK a)).1
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun a _ => hterm a)
  refine ⟨hmodel, hid, by linarith only [hid, hinit.1, hsum], ?_⟩
  constructor
  · intro he
    have hi : kl (initial P) μ = 0 := by linarith only [hid, he, hinit.1, hsum]
    have hz : (∑ a, visits P a * kl (fitted P a) (K a)) = 0 := by
      linarith only [hid, he, hi]
    refine ⟨(hinit.2.mp hi).symm, ?_⟩
    funext a
    have ha := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => hterm i)).mp hz a (Finset.mem_univ a)
    have hk := (mul_eq_zero.mp ha).resolve_left (visits_pos hn hP a).ne'
    exact ((kl_facts (hW a) (hK a)).2.mp hk).symm
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **Pooling transition counts gives the unique homogeneous Markov approximation in forward KL.**
Given a strictly positive law on words of $n+1$ symbols over a finite alphabet, $n>0$, use
its initial marginal and divide the expected count of each ordered pair by the expected
number of departures from that pair's first symbol. Against any positive homogeneous chain,
the excess divergence in nats equals the initial KL plus the transition-row KLs weighted by
expected departures. The fitted initial law and all rows are uniquely determined.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §12.3, proof of Theorem 12.5, pp. 235–236, uses the initial marginal and
finite-memory conditional law to approximate a stationary source. Pooling transition counts
of arbitrary nonstationary blocks, the excess identity and uniqueness are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem pooled_markov_likelihood_projection {n : ℕ} (hn : 0 < n)
    (P : (Fin (n + 1) → A) → ℝ) (hp : ∀ w, 0 < P w) (pn : ∑ w, P w = 1) :
    let law := fun q : A → ℝ => (∀ a, 0 < q a) ∧ (∑ a,q a) = 1
    let init := fun a => ∑ w, if w 0 = a then P w else 0
    let N := fun a b : A => ∑ j : Fin n, ∑ w, if (w j.castSucc,w j.succ) = (a,b) then P w else 0
    let d := fun a => ∑ b, N a b
    let W := fun a b => N a b / d a
    let path := fun (q : A → ℝ) (K : A → A → ℝ) (w : Fin (n+1) → A) =>
      q (w 0) * ∏ j : Fin n, K (w j.castSucc) (w j.succ)
    let J := fun q K => ∑ w, P w * log (P w / path q K w)
    law init ∧ (∀ a, law (W a)) ∧ (∑ w, path init W w) = 1 ∧
      ∀ q K, law q → (∀ a, law (K a)) → (∑ w, path q K w) = 1 ∧
        J q K - J init W = (∑ a, init a * log (init a / q a)) +
          ∑ a,d a * ∑ b, W a b * log (W a b / K a b) ∧
        J init W ≤ J q K ∧ (J q K = J init W ↔ q = init ∧ K = W) := by
  intro law init N d W path J
  have h := best_model hn P ⟨hp,pn⟩
  refine ⟨h.1,h.2.1,h.2.2.1.2,?_⟩
  intro q K hq hK
  obtain ⟨modelLaw,gap,le,eq⟩ := h.2.2.2 q K hq hK
  exact ⟨modelLaw.2,gap,le,eq⟩

end InformationTheory.PooledMarkov
