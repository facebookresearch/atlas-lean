/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Finite Bernoulli model for random Bernoulli matrices

All probability in the proof of Tikhomirov's theorem (K. Tikhomirov, *Singularity of random
Bernoulli matrices*, Ann. of Math. 191 (2020), arXiv:1812.09016) is computed on the finite
space `ι → Bool` with the product weight `∏ i, if v i then q i else 1 - q i`. Probabilities
are weighted finite sums, so every event is allowed and conditioning is splitting a sum.

This file sets up that model, the Lévy concentration function of Bernoulli sums, the
threshold `threshold` of Section 5 of the paper, compressible and incompressible vectors, and a
choice of unit normal vector.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open Finset Matrix

/-- Coordinatewise probabilities in `[0, 1]`. -/
def IsProbVec {ι : Type*} (q : ι → ℝ) : Prop := ∀ i, 0 ≤ q i ∧ q i ≤ 1

/-- A constant vector with value in `[0, 1]` is a probability vector. -/
theorem isProbVec_const {ι : Type*} {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    IsProbVec (fun _ : ι => p) :=
  fun _ => ⟨h₀, h₁⟩

section Weights

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Product weight of a Boolean vector: coordinate `i` is `true` with probability `q i`. -/
noncomputable def wWeight (q : ι → ℝ) (v : ι → Bool) : ℝ :=
  ∏ i, if v i then q i else 1 - q i

/-- Expectation of `f` under the product weight `wWeight q`. -/
noncomputable def wExp (q : ι → ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ v, wWeight q v * f v

/-- Probability of a set of Boolean vectors under the product weight `wWeight q`. -/
noncomputable def wProb (q : ι → ℝ) (S : Set (ι → Bool)) : ℝ :=
  ∑ v, S.indicator (wWeight q) v

/-- Expectation under i.i.d. Bernoulli(`p`) coordinates. -/
noncomputable abbrev bernExp (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  wExp (fun _ : ι => p) f

/-- Probability under i.i.d. Bernoulli(`p`) coordinates. -/
noncomputable abbrev bernProb (p : ℝ) (S : Set (ι → Bool)) : ℝ :=
  wProb (fun _ : ι => p) S

omit [DecidableEq ι] [DecidableEq κ] in
/-- Product weights of a probability vector are nonnegative. -/
theorem wWeight_nonneg {q : ι → ℝ} (hq : IsProbVec q) (v : ι → Bool) : 0 ≤ wWeight q v :=
  Finset.prod_nonneg fun i _ => by
    by_cases h : v i <;> simp [h, (hq i).1, (hq i).2]

/-- The product weights sum to one. -/
theorem sum_wWeight (q : ι → ℝ) : ∑ v, wWeight q v = 1 := by
  unfold wWeight
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b then q i else 1 - q i)]
  simp

/-- The probability of `S` is the expectation of its indicator. -/
theorem wProb_eq_wExp (q : ι → ℝ) (S : Set (ι → Bool)) :
    wProb q S = wExp q (S.indicator 1) := by
  unfold wProb wExp
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v ∈ S <;> simp [h]

/-- The whole space has probability one. -/
theorem wProb_univ (q : ι → ℝ) : wProb q Set.univ = 1 := by
  simp [wProb, sum_wWeight]

/-- Probabilities are nonnegative. -/
theorem wProb_nonneg {q : ι → ℝ} (hq : IsProbVec q) (S : Set (ι → Bool)) : 0 ≤ wProb q S := by
  exact Finset.sum_nonneg fun v _ => Set.indicator_nonneg (fun v _ => wWeight_nonneg hq v) v

/-- Probability is monotone under inclusion. -/
theorem wProb_mono {q : ι → ℝ} (hq : IsProbVec q) {S T : Set (ι → Bool)} (h : S ⊆ T) :
    wProb q S ≤ wProb q T := by
  exact Finset.sum_le_sum fun v _ =>
    Set.indicator_le_indicator_of_subset h (fun v => wWeight_nonneg hq v) v

/-- Probabilities are at most one. -/
theorem wProb_le_one {q : ι → ℝ} (hq : IsProbVec q) (S : Set (ι → Bool)) : wProb q S ≤ 1 := by
  rw [← wProb_univ q]
  exact wProb_mono hq (Set.subset_univ S)

/-- Union bound for two events. -/
theorem wProb_union_le {q : ι → ℝ} (hq : IsProbVec q) (S T : Set (ι → Bool)) :
    wProb q (S ∪ T) ≤ wProb q S + wProb q T := by
  unfold wProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have h0 := wWeight_nonneg hq v
  by_cases hS : v ∈ S <;> by_cases hT : v ∈ T <;> simp [hS, hT, h0]

/-- Union bound over a finite family. -/
theorem wProb_biUnion_le {α : Type*} {q : ι → ℝ} (hq : IsProbVec q) (s : Finset α)
    (S : α → Set (ι → Bool)) : wProb q (⋃ a ∈ s, S a) ≤ ∑ a ∈ s, wProb q (S a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wProb]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (wProb_union_le hq _ _).trans (add_le_add le_rfl ih)

/-- The probability of the complement is one minus the probability. -/
theorem wProb_compl {q : ι → ℝ} (S : Set (ι → Bool)) : wProb q Sᶜ = 1 - wProb q S := by
  have h : wProb q S + wProb q Sᶜ = 1 := by
    rw [← wProb_univ q]
    unfold wProb
    rw [← Finset.sum_add_distrib]
    simp
  linarith

/-- Expectation is monotone. -/
theorem wExp_mono {q : ι → ℝ} (hq : IsProbVec q) {f g : (ι → Bool) → ℝ} (h : ∀ v, f v ≤ g v) :
    wExp q f ≤ wExp q g := by
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (wWeight_nonneg hq v)

/-- Expectation is additive. -/
theorem wExp_add (q : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    wExp q (fun v => f v + g v) = wExp q f + wExp q g := by
  simp [wExp, mul_add, Finset.sum_add_distrib]

/-- Expectation commutes with multiplication by a constant. -/
theorem wExp_const_mul (q : ι → ℝ) (c : ℝ) (f : (ι → Bool) → ℝ) :
    wExp q (fun v => c * f v) = c * wExp q f := by
  simp only [wExp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- The expectation of a constant is that constant. -/
theorem wExp_const (q : ι → ℝ) (c : ℝ) : wExp q (fun _ => c) = c := by
  simp [wExp, ← Finset.sum_mul, sum_wWeight]

/-- Markov's inequality. -/
theorem wProb_le_wExp_div {q : ι → ℝ} (hq : IsProbVec q) {f : (ι → Bool) → ℝ}
    (hf : ∀ v, 0 ≤ f v) {a : ℝ} (ha : 0 < a) :
    wProb q {v | a ≤ f v} ≤ wExp q f / a := by
  rw [le_div_iff₀ ha, wProb_eq_wExp, mul_comm, ← wExp_const_mul]
  refine wExp_mono hq fun v => ?_
  by_cases h : a ≤ f v
  · simp [h]
  · simp [Set.indicator_of_notMem (show v ∉ {v | a ≤ f v} from h), hf v]

/-- Independence of coordinates: the expectation of a product of coordinate functions. -/
theorem wExp_prod (q : ι → ℝ) (g : ι → Bool → ℝ) :
    wExp q (fun v => ∏ i, g i (v i)) = ∏ i, (q i * g i true + (1 - q i) * g i false) := by
  have h : ∀ i, q i * g i true + (1 - q i) * g i false =
      ∑ b, (if b then q i else 1 - q i) * g i b := fun i => by simp
  rw [Finset.prod_congr rfl (fun i _ => h i), Fintype.prod_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [wWeight, Finset.prod_mul_distrib]

/-- Fubini on a disjoint union of index sets. -/
theorem wExp_sumElim (q : ι → ℝ) (r : κ → ℝ) (f : (ι ⊕ κ → Bool) → ℝ) :
    wExp (Sum.elim q r) f = wExp q (fun u => wExp r (fun w => f (Sum.elim u w))) := by
  unfold wExp
  simp_rw [Finset.mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ Bool) _ _ fun v => ?_
  simp [Equiv.sumArrowEquivProdArrow, wWeight, Fintype.prod_sum_type, mul_assoc]
  rfl

/-- Reindexing the coordinates along an equivalence. -/
theorem wExp_comp_equiv (q : ι → ℝ) (σ : κ ≃ ι) (f : (κ → Bool) → ℝ) :
    wExp q (fun v => f (v ∘ σ)) = wExp (q ∘ σ) f := by
  unfold wExp
  symm
  refine Fintype.sum_equiv (σ.arrowCongr (Equiv.refl Bool)) _ _ fun u => ?_
  have h1 : (σ.arrowCongr (Equiv.refl Bool) u) ∘ σ = u := by
    ext k; simp [Equiv.arrowCongr_apply]
  dsimp only
  rw [h1]
  congr 1
  unfold wWeight
  exact Fintype.prod_equiv σ _ _ fun k => by simp [Equiv.arrowCongr_apply]

/-- Marginals: a function of the coordinates in the image of an embedding. -/
theorem wExp_comp_embedding (q : ι → ℝ) (e : κ ↪ ι) (f : (κ → Bool) → ℝ) :
    wExp q (fun v => f (v ∘ e)) = wExp (q ∘ e) f := by
  classical
  set σ : κ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range e)) with hσdef
  have hσ : ∀ k, σ (Sum.inl k) = e k := fun k => by simp [hσdef]
  calc wExp q (fun v => f (v ∘ e))
      = wExp q (fun v => (fun w : κ ⊕ ↥(Set.range e)ᶜ → Bool => f (w ∘ Sum.inl)) (v ∘ σ)) := by
        rfl
    _ = wExp (q ∘ σ) (fun w => f (w ∘ Sum.inl)) :=
        wExp_comp_equiv q σ (fun w : κ ⊕ ↥(Set.range e)ᶜ → Bool => f (w ∘ Sum.inl))
    _ = wExp (Sum.elim (q ∘ e) (q ∘ σ ∘ Sum.inr)) (fun w => f (w ∘ Sum.inl)) := by
        congr 1; funext x; cases x <;> simp [hσ]
    _ = wExp (q ∘ e) f := by
        rw [wExp_sumElim]; simp [wExp_const]

/-- Marginals: an event depending on the coordinates in the image of an embedding. -/
theorem wProb_comp_embedding (q : ι → ℝ) (e : κ ↪ ι) (S : Set (κ → Bool)) :
    wProb q {v | v ∘ e ∈ S} = wProb (q ∘ e) S := by
  rw [wProb_eq_wExp, wProb_eq_wExp, ← wExp_comp_embedding]
  rfl

/-- Independent rows: on `α × β`, functions of distinct rows are independent. -/
theorem bernExp_prod_rows {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (p : ℝ) (g : α → (β → Bool) → ℝ) :
    bernExp p (fun v : α × β → Bool => ∏ a, g a (fun b => v (a, b))) =
      ∏ a, bernExp p (g a) := by
  change wExp _ _ = ∏ a, wExp _ _
  unfold wExp
  rw [Fintype.prod_sum (fun a (u : β → Bool) => wWeight (fun _ => p) u * g a u)]
  refine Fintype.sum_equiv (Equiv.curry α β Bool) _ _ fun v => ?_
  simp only [wWeight, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  rfl

/-- Independent rows: the probability that every row lies in its own set is the product of
the row probabilities. -/
theorem bernProb_rows {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (p : ℝ)
    (S : α → Set (β → Bool)) :
    bernProb p {v : α × β → Bool | ∀ a, (fun b => v (a, b)) ∈ S a} = ∏ a, bernProb p (S a) := by
  have h : ({v : α × β → Bool | ∀ a, (fun b => v (a, b)) ∈ S a}).indicator
      (1 : (α × β → Bool) → ℝ) =
      fun v => ∏ a, (S a).indicator 1 (fun b => v (a, b)) := by
    funext v
    by_cases hv : ∀ a, (fun b => v (a, b)) ∈ S a
    · rw [Set.indicator_of_mem (show v ∈ {v : α × β → Bool | ∀ a, (fun b => v (a, b)) ∈ S a}
        from hv)]
      simp [hv]
    · push Not at hv
      obtain ⟨a, ha⟩ := hv
      rw [Set.indicator_of_notMem
        (fun h : v ∈ {v : α × β → Bool | ∀ a, (fun b => v (a, b)) ∈ S a} => ha (h a))]
      exact (Finset.prod_eq_zero (Finset.mem_univ a) (Set.indicator_of_notMem ha _)).symm
  have := bernExp_prod_rows p (fun a => (S a).indicator (1 : (β → Bool) → ℝ))
  simp only [wProb_eq_wExp, h]
  exact this

-- The identity holds for every `p`; `hp` only makes `2 * p` a probability.
/-- Bernoulli(`p`) as the product of a Bernoulli(`2p`) selector and a fair coin. -/
theorem bernExp_eq_and {p : ℝ} (_hp : 2 * p ≤ 1) (f : (ι → Bool) → ℝ) :
    bernExp p f =
      bernExp (2 * p) (fun d => bernExp (1 / 2) (fun e => f (fun i => d i && e i))) := by
  classical
  set F : ι → Bool → Bool → Bool → ℝ := fun _ b x y =>
    if (x && y) = b then (if x then 2 * p else 1 - 2 * p) * (if y then 1 / 2 else 1 - 1 / 2)
    else 0 with hF
  have key : ∀ v : ι → Bool, ∑ d : ι → Bool, ∑ e : ι → Bool,
      (if (fun i => d i && e i) = v then wWeight (fun _ => 2 * p) d * wWeight (fun _ => 1 / 2) e
        else 0) = wWeight (fun _ => p) v := by
    intro v
    have h1 : ∀ d e : ι → Bool,
        (if (fun i => d i && e i) = v then
          wWeight (fun _ => 2 * p) d * wWeight (fun _ => 1 / 2) e else 0) =
        ∏ i, F i (v i) (d i) (e i) := by
      intro d e
      by_cases h : (fun i => d i && e i) = v
      · rw [ite_eq_left h, wWeight, wWeight, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hF]; dsimp only; rw [ite_eq_left (congrFun h i)]
      · rw [ite_eq_right h]
        obtain ⟨i, hi⟩ : ∃ i, (d i && e i) ≠ v i := by
          by_contra hc; push Not at hc; exact h (funext hc)
        refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
        rw [hF]; dsimp only; rw [ite_eq_right hi]
    simp_rw [h1]
    have h2 : ∑ d : ι → Bool, ∑ e : ι → Bool, ∏ i, F i (v i) (d i) (e i) =
        ∏ i, ∑ x, ∑ y, F i (v i) x y := by
      rw [Fintype.prod_sum (fun i x => ∑ y, F i (v i) x y)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Fintype.prod_sum (fun i y => F i (v i) (d i) y)]
    rw [h2, wWeight]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases v i <;> simp [hF] <;> ring
  change wExp _ f = wExp _ (fun d => wExp _ (fun e => f (fun i => d i && e i)))
  unfold wExp
  calc ∑ v, wWeight (fun _ => p) v * f v
      = ∑ v, (∑ d : ι → Bool, ∑ e : ι → Bool,
          (if (fun i => d i && e i) = v then
            wWeight (fun _ => 2 * p) d * wWeight (fun _ => 1 / 2) e else 0)) * f v := by
        simp_rw [key]
    _ = ∑ d : ι → Bool, ∑ e : ι → Bool, ∑ v,
          (if (fun i => d i && e i) = v then
            wWeight (fun _ => 2 * p) d * wWeight (fun _ => 1 / 2) e else 0) * f v := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum,
          mul_assoc]

/-- A point of `S` contributes its own weight to `wProb q S`. -/
theorem wWeight_le_wProb {q : ι → ℝ} (hq : IsProbVec q) {S : Set (ι → Bool)} {v : ι → Bool}
    (hv : v ∈ S) : wWeight q v ≤ wProb q S := by
  unfold wProb
  rw [← Set.indicator_of_mem hv (wWeight q)]
  exact Finset.single_le_sum (fun w _ => Set.indicator_nonneg (fun w _ => wWeight_nonneg hq w) w)
    (Finset.mem_univ v)

/-- Fubini for two independent product weights: the order of integration can be swapped. -/
theorem wExp_comm (q : ι → ℝ) (r : κ → ℝ) (F : (ι → Bool) → (κ → Bool) → ℝ) :
    wExp q (fun u => wExp r (fun w => F u w)) = wExp r (fun w => wExp q (fun u => F u w)) := by
  unfold wExp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => by ring

end Weights

section Sums

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The random sum `∑ i, b i * x i` at the Boolean point `v`. -/
noncomputable def bsum (x : ι → ℝ) (v : ι → Bool) : ℝ :=
  ∑ i, if v i then x i else 0

/-- Small-ball probability `P(|∑ b i x i - c| ≤ t)` for i.i.d. Bernoulli(`p`) coefficients. -/
noncomputable def smallBall (p : ℝ) (x : ι → ℝ) (c t : ℝ) : ℝ :=
  bernProb p {v | |bsum x v - c| ≤ t}

/-- **Lévy concentration function** of a Bernoulli sum:
`levyConc p x t = sup_c P(|∑ i, b i * x i - c| ≤ t)` with `b i` i.i.d. Bernoulli(`p`). -/
noncomputable def levyConc (p : ℝ) (x : ι → ℝ) (t : ℝ) : ℝ :=
  ⨆ c : ℝ, smallBall p x c t

/-- Small-ball probabilities are nonnegative. -/
theorem smallBall_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ι → ℝ) (c t : ℝ) :
    0 ≤ smallBall p x c t :=
  wProb_nonneg (isProbVec_const hp₀ hp₁) _

/-- Small-ball probabilities are at most one. -/
theorem smallBall_le_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ι → ℝ) (c t : ℝ) :
    smallBall p x c t ≤ 1 :=
  wProb_le_one (isProbVec_const hp₀ hp₁) _

/-- Small-ball probabilities are monotone in the radius. -/
theorem smallBall_mono {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ι → ℝ) (c : ℝ) {t t' : ℝ}
    (h : t ≤ t') : smallBall p x c t ≤ smallBall p x c t' :=
  wProb_mono (isProbVec_const hp₀ hp₁) fun _ hv => le_trans hv h

/-- Each small-ball probability is bounded by the Lévy concentration function. -/
theorem smallBall_le_levyConc {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ι → ℝ) (c t : ℝ) :
    smallBall p x c t ≤ levyConc p x t := by
  refine le_ciSup (f := fun a => smallBall p x a t) ⟨1, ?_⟩ c
  rintro _ ⟨a, rfl⟩
  exact smallBall_le_one hp₀ hp₁ x a t

/-- A uniform bound on small-ball probabilities bounds the Lévy concentration function. -/
theorem levyConc_le_of_forall {p : ℝ} {x : ι → ℝ} {t c : ℝ}
    (h : ∀ a, smallBall p x a t ≤ c) : levyConc p x t ≤ c := by
  exact ciSup_le h

/-- The Lévy concentration function is nonnegative. -/
theorem levyConc_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ι → ℝ) (t : ℝ) :
    0 ≤ levyConc p x t := by
  exact (smallBall_nonneg hp₀ hp₁ x 0 t).trans (smallBall_le_levyConc hp₀ hp₁ x 0 t)

/-- The Lévy concentration function is at most one. -/
theorem levyConc_le_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ι → ℝ) (t : ℝ) :
    levyConc p x t ≤ 1 := by
  exact ciSup_le fun c => smallBall_le_one hp₀ hp₁ x c t

/-- The Lévy concentration function is monotone in the radius. -/
theorem levyConc_mono {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ι → ℝ) {t t' : ℝ}
    (h : t ≤ t') : levyConc p x t ≤ levyConc p x t' := by
  exact ciSup_le fun c =>
    (smallBall_mono hp₀ hp₁ x c h).trans (smallBall_le_levyConc hp₀ hp₁ x c t')

/-- Adding independent summands does not increase the concentration. -/
theorem levyConc_le_levyConc_subtype {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ι → ℝ)
    (s : Finset ι) (t : ℝ) : levyConc p x t ≤ levyConc p (fun i : s => x i) t := by
  classical
  have hq := isProbVec_const (ι := {i // i ∉ s}) hp₀ hp₁
  refine levyConc_le_of_forall fun c => ?_
  set σ : {i // i ∈ s} ⊕ {i // i ∉ s} ≃ ι := Equiv.sumCompl (fun i => i ∈ s) with hσ
  set xs : s → ℝ := fun i => x i
  set xr : {i // i ∉ s} → ℝ := fun i => x i
  have hb : ∀ u w, bsum x ((Sum.elim u w) ∘ σ.symm) = bsum xs u + bsum xr w := by
    intro u w
    unfold bsum
    rw [← Fintype.sum_equiv σ (fun j => if ((Sum.elim u w) ∘ σ.symm) (σ j) then x (σ j) else 0)
      _ (fun _ => rfl), Fintype.sum_sum_type]
    simp [hσ, xs, xr]
  set G : ({i // i ∈ s} ⊕ {i // i ∉ s} → Bool) → ℝ := fun w =>
    ({v | |bsum x v - c| ≤ t} : Set (ι → Bool)).indicator 1 (w ∘ σ.symm) with hG
  have hconst : (fun _ : ι => p) ∘ σ = Sum.elim (fun _ => p) (fun _ => p) := by
    funext j; cases j <;> rfl
  calc smallBall p x c t
      = wExp (fun _ : ι => p) (fun v => G (v ∘ σ)) := by
        rw [smallBall, bernProb, wProb_eq_wExp]
        congr 1; funext v
        simp only [hG, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    _ = wExp (fun _ : s => p) (fun u => wExp (fun _ : {i // i ∉ s} => p)
          (fun w => G (Sum.elim u w))) := by
        rw [wExp_comp_equiv, hconst, wExp_sumElim]
    _ = wExp (fun _ : {i // i ∉ s} => p) (fun w => wExp (fun _ : s => p)
          (fun u => G (Sum.elim u w))) := wExp_comm _ _ _
    _ ≤ wExp (fun _ : {i // i ∉ s} => p) (fun _ => levyConc p xs t) := by
        refine wExp_mono hq fun w => ?_
        have : wExp (fun _ : s => p) (fun u => G (Sum.elim u w)) =
            smallBall p xs (c - bsum xr w) t := by
          rw [smallBall, bernProb, wProb_eq_wExp]
          congr 1; funext u
          simp only [hG, Set.indicator_apply, Set.mem_ofPred_eq, hb, Pi.one_apply]
          congr 2
          ring_nf
        rw [this]
        exact smallBall_le_levyConc hp₀ hp₁ xs _ t
    _ = levyConc p xs t := wExp_const _ _

/-- Scaling the coefficients by `c ≠ 0` scales the radius by `|c|`. -/
theorem levyConc_smul {p : ℝ} (x : ι → ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    levyConc p (fun i => c * x i) (|c| * t) = levyConc p x t := by
  unfold levyConc
  have h : ∀ a, smallBall p (fun i => c * x i) a (|c| * t) = smallBall p x (a / c) t := by
    intro a
    unfold smallBall
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq]
    have : bsum (fun i => c * x i) v - a = c * (bsum x v - a / c) := by
      unfold bsum
      rw [mul_sub, Finset.mul_sum, mul_div_cancel₀ _ hc]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [this, abs_mul]
    exact mul_le_mul_iff_of_pos_left (abs_pos.mpr hc)
  simp_rw [h]
  have hs : Function.Surjective (fun a : ℝ => a / c) := fun b => ⟨b * c, by field_simp⟩
  exact congrArg sSup (hs.range_comp (fun a => smallBall p x a t))

-- The supremum is attained for every `p`; the hypotheses fix the intended range.
/-- The supremum in `levyConc` is attained: the small-ball set takes finitely many values. -/
theorem exists_smallBall_eq_levyConc {p : ℝ} (_hp₀ : 0 ≤ p) (_hp₁ : p ≤ 1) (x : ι → ℝ) (t : ℝ) :
    ∃ c, smallBall p x c t = levyConc p x t := by
  have hfin : (Set.range fun c => smallBall p x c t).Finite := by
    refine (Set.finite_range (fun S : Set (ι → Bool) => wProb (fun _ => p) S)).subset ?_
    rintro _ ⟨c, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := (Set.range_nonempty _).csSup_mem hfin
  exact ⟨c, hc⟩

-- The covering holds for every `t`; for `t < 0` both sides vanish.
/-- A ball of radius `2t` is covered by two balls of radius `t`. -/
theorem smallBall_two_mul_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ι → ℝ) (c : ℝ)
    {t : ℝ} (_ht : 0 ≤ t) : smallBall p x c (2 * t) ≤ 2 * levyConc p x t := by
  have hq := isProbVec_const (ι := ι) hp₀ hp₁
  have hsub : {v | |bsum x v - c| ≤ 2 * t} ⊆
      {v | |bsum x v - (c - t)| ≤ t} ∪ {v | |bsum x v - (c + t)| ≤ t} := by
    intro v hv
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hv ⊢
    obtain ⟨h1, h2⟩ := abs_le.mp hv
    by_cases h : bsum x v ≤ c
    · left; rw [abs_le]; constructor <;> linarith
    · right; rw [abs_le]; constructor <;> linarith
  calc smallBall p x c (2 * t)
      ≤ smallBall p x (c - t) t + smallBall p x (c + t) t :=
        (wProb_mono hq hsub).trans (wProb_union_le hq _ _)
    _ ≤ 2 * levyConc p x t := by
        linarith [smallBall_le_levyConc hp₀ hp₁ x (c - t) t,
          smallBall_le_levyConc hp₀ hp₁ x (c + t) t]

/-- The point mass at `b = 0` gives `levyConc p x t ≥ (1 - p) ^ card ι`. -/
theorem one_sub_pow_le_levyConc {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ι → ℝ) {t : ℝ}
    (ht : 0 ≤ t) : (1 - p) ^ Fintype.card ι ≤ levyConc p x t := by
  refine le_trans ?_ (smallBall_le_levyConc hp₀ hp₁ x 0 t)
  have hmem : (fun _ => false) ∈ {v : ι → Bool | |bsum x v - 0| ≤ t} := by simp [bsum, ht]
  calc (1 - p) ^ Fintype.card ι = wWeight (fun _ => p) (fun _ : ι => false) := by
        simp [wWeight, Finset.prod_const, Finset.card_univ]
    _ ≤ smallBall p x 0 t := wWeight_le_wProb (isProbVec_const hp₀ hp₁) hmem

/-- **Threshold** `𝒯_p(x, L)` (Section 5 of the paper): the supremum of all `t ∈ (0, 1]` with
`levyConc p x t > L * t`. -/
noncomputable def threshold (p : ℝ) (x : ι → ℝ) (L : ℝ) : ℝ :=
  sSup {t : ℝ | t ∈ Set.Ioc 0 1 ∧ L * t < levyConc p x t}

/-- The set defining the threshold is bounded above by one. -/
theorem threshold_bddAbove (p : ℝ) (x : ι → ℝ) (L : ℝ) :
    BddAbove {t : ℝ | t ∈ Set.Ioc 0 1 ∧ L * t < levyConc p x t} :=
  ⟨1, fun _ ht => ht.1.2⟩

/-- The threshold is nonnegative. -/
theorem threshold_nonneg (p : ℝ) (x : ι → ℝ) (L : ℝ) : 0 ≤ threshold p x L :=
  Real.sSup_nonneg fun _ ht => ht.1.1.le

/-- The threshold is at most one. -/
theorem threshold_le_one (p : ℝ) (x : ι → ℝ) (L : ℝ) : threshold p x L ≤ 1 := by
  exact Real.sSup_le (fun _ ht => ht.1.2) zero_le_one

/-- For `p < 1` and `L > 0` the threshold is positive. -/
theorem threshold_pos {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) (x : ι → ℝ) {L : ℝ} (hL : 0 < L) :
    0 < threshold p x L := by
  set a := (1 - p) ^ Fintype.card ι with ha
  have ha0 : 0 < a := pow_pos (by linarith) _
  set t := min 1 (a / (2 * L)) with htdef
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have hmem : t ∈ {t : ℝ | t ∈ Set.Ioc 0 1 ∧ L * t < levyConc p x t} := by
    refine ⟨⟨ht0, min_le_left _ _⟩, ?_⟩
    calc L * t ≤ L * (a / (2 * L)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le
      _ = a / 2 := by field_simp
      _ < a := by linarith
      _ ≤ levyConc p x t := one_sub_pow_le_levyConc hp₀ hp₁.le x ht0.le
  exact ht0.trans_le (le_csSup (threshold_bddAbove p x L) hmem)

/-- The defining property of the threshold, in the form the net argument uses. -/
theorem levyConc_le_mul_max_threshold {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ι → ℝ)
    {L : ℝ} (hL : 1 ≤ L) {t : ℝ} (ht : 0 < t) :
    levyConc p x t ≤ L * max t (threshold p x L) := by
  set T := threshold p x L with hTdef
  have hL0 : 0 < L := by linarith
  have h1 := levyConc_le_one hp₀ hp₁ x t
  by_cases ht1 : 1 < t
  · calc levyConc p x t ≤ 1 := h1
      _ ≤ L * t := by nlinarith
      _ ≤ L * max t T := mul_le_mul_of_nonneg_left (le_max_left _ _) hL0.le
  push Not at ht1
  by_cases hlt : L * t < levyConc p x t
  · have htT : t ≤ T := le_csSup (threshold_bddAbove p x L) ⟨⟨ht, ht1⟩, hlt⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hL0.le)
    have key : ∀ t', T < t' → levyConc p x t ≤ L * t' := by
      intro t' ht'
      by_cases ht'1 : t' ≤ 1
      · have hnot : ¬ L * t' < levyConc p x t' := fun h =>
          absurd (le_csSup (threshold_bddAbove p x L) ⟨⟨by linarith, ht'1⟩, h⟩) (not_le.mpr ht')
        push Not at hnot
        exact (levyConc_mono hp₀ hp₁ x (htT.trans ht'.le)).trans hnot
      · push Not at ht'1
        nlinarith
    have hdiv : levyConc p x t / L ≤ T := le_of_forall_gt_imp_ge_of_dense fun a ha => by
      rw [div_le_iff₀ hL0]
      linarith [key a ha]
    rw [div_le_iff₀ hL0] at hdiv
    linarith
  · push Not at hlt
    exact hlt.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hL0.le)

/-- If `levyConc p x t ≤ L * t` for all `t ∈ (T, 1]`, then the threshold is at most `T`. -/
theorem threshold_le_of_forall {p : ℝ} {x : ι → ℝ} {L T : ℝ} (hT : 0 ≤ T)
    (h : ∀ t, T < t → t ≤ 1 → levyConc p x t ≤ L * t) : threshold p x L ≤ T := by
  refine Real.sSup_le (fun t ht => ?_) hT
  obtain ⟨⟨_, ht1⟩, hlt⟩ := ht
  by_contra hc
  push Not at hc
  exact absurd (h t hc ht1) (not_le.mpr hlt)

/-- The point mass at zero gives the lower bound `(1 - p) ^ card ι / L` on the threshold. -/
theorem threshold_ge {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : ι → ℝ) {L : ℝ} (hL : 1 ≤ L) :
    (1 - p) ^ Fintype.card ι / L ≤ threshold p x L := by
  set a := (1 - p) ^ Fintype.card ι with ha
  have hL0 : 0 < L := by linarith
  have ha1 : a ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hT0 := threshold_nonneg p x L
  by_contra hc
  push Not at hc
  set t := (threshold p x L + a / L) / 2 with htdef
  have htT : threshold p x L < t := by linarith
  have hta : t < a / L := by linarith
  have hmem : t ∈ {t : ℝ | t ∈ Set.Ioc 0 1 ∧ L * t < levyConc p x t} := by
    refine ⟨⟨by linarith, ?_⟩, ?_⟩
    · have : a / L ≤ 1 := div_le_one_of_le₀ (ha1.trans hL) hL0.le
      linarith
    · calc L * t < L * (a / L) := mul_lt_mul_of_pos_left hta hL0
        _ = a := mul_div_cancel₀ _ hL0.ne'
        _ ≤ levyConc p x t := one_sub_pow_le_levyConc hp₀ hp₁ x (by linarith)
  exact absurd (le_csSup (threshold_bddAbove p x L) hmem) (not_le.mpr htT)

end Sums

section Vectors

variable {m n : ℕ}

/-- The 0/1 real matrix of a Boolean matrix. -/
def boolMat {α β : Type*} (b : α × β → Bool) : Matrix α β ℝ :=
  Matrix.of fun i j => if b (i, j) then 1 else 0

/-- The constant matrix `s * J`. -/
def constMat {α β : Type*} (s : ℝ) : Matrix α β ℝ :=
  Matrix.of fun _ _ => s

/-- The `j`-th column of a real matrix, as a Euclidean vector. -/
def colVec {α β : Type*} (M : Matrix α β ℝ) (j : β) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 fun i => M i j

/-- `x` is a unit vector of the event `‖M x‖ ≤ r`. -/
def HasSmallImage {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (M : Matrix α β ℝ)
    (S : Set (EuclideanSpace ℝ β)) (r : ℝ) : Prop :=
  ∃ x ∈ S, ‖M.toEuclideanLin x‖ ≤ r

/-- The unit sphere of `ℝ^n`. -/
def unitSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖x‖ = 1}

/-- **Compressible vectors** `Comp_n(δ, ν)`: unit vectors within Euclidean distance `ν` of a
vector with at most `δ n` nonzero coordinates. -/
def Comp (n : ℕ) (δ ν : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ = 1 ∧ ∃ y : EuclideanSpace ℝ (Fin n), ({i | y i ≠ 0}.ncard : ℝ) ≤ δ * n ∧
    ‖x - y‖ ≤ ν}

/-- **Incompressible vectors** `Incomp_n(δ, ν)`: unit vectors that are not compressible. -/
def Incomp (n : ℕ) (δ ν : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖x‖ = 1 ∧ x ∉ Comp n δ ν}

/-- Every unit vector is compressible or incompressible. -/
theorem unitSphere_subset_comp_union (n : ℕ) (δ ν : ℝ) :
    unitSphere n ⊆ Comp n δ ν ∪ Incomp n δ ν := by
  intro x hx
  by_cases h : x ∈ Comp n δ ν
  · exact Or.inl h
  · exact Or.inr ⟨hx, h⟩

/-- An incompressible vector has at least `δ n` coordinates of size at least `ν / √n`. -/
theorem le_ncard_of_mem_incomp {δ ν : ℝ} (hν : 0 ≤ ν) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Incomp n δ ν) : δ * n ≤ ({i | ν / Real.sqrt n ≤ |x i|}.ncard : ℝ) := by
  obtain ⟨hx1, hxc⟩ := hx
  by_contra hlt
  push Not at hlt
  apply hxc
  set B : Set (Fin n) := {i | ν / Real.sqrt n ≤ |x i|} with hB
  refine ⟨hx1, WithLp.toLp 2 (fun i => if ν / Real.sqrt n ≤ |x i| then x i else 0), ?_, ?_⟩
  · have hsub : {i | (WithLp.toLp 2 (fun i => if ν / Real.sqrt n ≤ |x i| then x i else 0) :
        EuclideanSpace ℝ (Fin n)) i ≠ 0} ⊆ B := by
      intro i hi
      by_contra hc
      simp only [Set.mem_ofPred_eq] at hi
      exact hi (ite_eq_right hc)
    have := Set.ncard_le_ncard hsub (Set.toFinite B)
    have : (({i | (WithLp.toLp 2 (fun i => if ν / Real.sqrt n ≤ |x i| then x i else 0) :
        EuclideanSpace ℝ (Fin n)) i ≠ 0}.ncard : ℕ) : ℝ) ≤ (B.ncard : ℝ) := by exact_mod_cast this
    linarith
  · rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq hν).le
    have hcoord : ∀ i, ‖(x - WithLp.toLp 2 (fun i => if ν / Real.sqrt n ≤ |x i| then x i else 0) :
        EuclideanSpace ℝ (Fin n)) i‖ ^ 2 ≤ ν ^ 2 / n := by
      intro i
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      split_ifs with h
      · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · push Not at h
        have h2 : |x i| ^ 2 ≤ (ν / Real.sqrt n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h.le 2
        rw [sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h2
        simpa using h2
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simpa using sq_nonneg ν
    · calc ∑ i, ‖(x - WithLp.toLp 2 (fun i => if ν / Real.sqrt n ≤ |x i| then x i else 0) :
            EuclideanSpace ℝ (Fin n)) i‖ ^ 2
          ≤ ∑ _i : Fin n, ν ^ 2 / n := Finset.sum_le_sum fun i _ => hcoord i
        _ = ν ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

open Classical in
/-- A chosen unit vector orthogonal to every vector of `S` (zero if none exists). -/
noncomputable def unitNormal (S : Set (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) :=
  if h : ∃ y : EuclideanSpace ℝ (Fin n), ‖y‖ = 1 ∧ ∀ v ∈ S, inner ℝ v y = 0 then h.choose
  else 0

/-- A set whose span has dimension less than `n` has a unit normal. -/
theorem unitNormal_spec_of_finrank_lt {S : Set (EuclideanSpace ℝ (Fin n))}
    (h : Module.finrank ℝ (Submodule.span ℝ S) < n) :
    ‖unitNormal S‖ = 1 ∧ ∀ v ∈ S, inner ℝ v (unitNormal S) = 0 := by
  have hex : ∃ y : EuclideanSpace ℝ (Fin n), ‖y‖ = 1 ∧ ∀ v ∈ S, inner ℝ v y = 0 := by
    set K := Submodule.span ℝ S
    have hK : 0 < Module.finrank ℝ Kᗮ := by
      have := K.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace_fin] at this
      omega
    obtain ⟨⟨z, hz⟩, hz0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hK
    have hz0' : z ≠ 0 := fun h => hz0 (by simp [h])
    refine ⟨(‖z‖⁻¹ : ℝ) • z, ?_, fun v hv => ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0')]
    · rw [inner_smul_right, Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hv) hz,
        mul_zero]
  rw [unitNormal, dite_eq_left hex]
  exact hex.choose_spec

/-- Fewer than `n` vectors in `ℝ^n` have a unit normal. -/
theorem unitNormal_spec {k : ℕ} (hk : k < n) (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    ‖unitNormal (Set.range v)‖ = 1 ∧ ∀ j, inner ℝ (v j) (unitNormal (Set.range v)) = 0 := by
  have h := unitNormal_spec_of_finrank_lt (S := Set.range v)
    ((finrank_range_le_card v).trans_lt (by simpa using hk))
  exact ⟨h.1, fun j => h.2 _ ⟨j, rfl⟩⟩

/-- The unit normal to all columns of `M` except column `k`. -/
noncomputable def normalExcept (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  unitNormal {v | ∃ j, j ≠ k ∧ v = colVec M j}

/-- `normalExcept M k` is a unit vector orthogonal to every column of `M` other than `k`. -/
theorem normalExcept_spec (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    ‖normalExcept M k‖ = 1 ∧ ∀ j, j ≠ k → inner ℝ (colVec M j) (normalExcept M k) = 0 := by
  have hS : {v | ∃ j, j ≠ k ∧ v = colVec M j} =
      Set.range (fun j : {j : Fin n // j ≠ k} => colVec M j) := by
    ext v
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨⟨j, hj⟩, rfl⟩
      exact ⟨j, hj, rfl⟩
  have hcard : Fintype.card {j : Fin n // j ≠ k} < n := by
    have := k.isLt
    simp
    omega
  have h := unitNormal_spec_of_finrank_lt (S := {v | ∃ j, j ≠ k ∧ v = colVec M j})
    (by rw [hS]; exact (finrank_range_le_card _).trans_lt hcard)
  exact ⟨h.1, fun j hj => h.2 _ ⟨j, hj, rfl⟩⟩

end Vectors

end MathlibExt.Probability.RandomBernoulliMatrices
