/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.Averaging.Defs
public import MathlibExt.Probability.RandomBernoulliMatrices.Averaging.Counting
public import MathlibExt.Probability.RandomBernoulliMatrices.Concentration
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real

/-!
# First delocalization estimates and the rough decay

* `sum_Ico_averaged_le`, `sum_Ico_averaged_le_long`: Lemma 4.4 of the paper (deterministic
  bounds on the mass of `f_{A,p,ℓ}` on integer intervals), from
  `levyConc_le_of_large_coords`.
  The statements assume `δ₀ ≤ 1`, as in the paper: for larger `δ₀` the bound fails.
* `exists_many_nondecay`: Lemma 4.6 of the paper.
* `card_rough_decay_le`: Proposition 4.5 of the paper (`L` may depend on `M`), by a union
  bound over the starting point and the path of a descendant sequence and sequential counting
  (`card_filter_many_le`) of the non-decaying steps.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open Finset

/-- The mass of `averaged p f x ℓ` on a finite set within distance `T` of a point is at most
the Lévy concentration function of `∑_{j < ℓ} b_j x_j` at scale `T`. -/
theorem sum_averaged_le_levyConc {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {f : ℤ → ℝ}
    (hf : IsProbMass f) (x : ℕ → ℤ) (ℓ : ℕ) (S : Finset ℤ) (c T : ℝ)
    (hS : ∀ t ∈ S, |(t : ℝ) - c| ≤ T) :
    ∑ t ∈ S, averaged p f x ℓ t ≤ levyConc p (fun j : Fin ℓ => (x j : ℝ)) T := by
  classical
  set σ : (Fin ℓ → Bool) → ℤ := fun v => ∑ j : Fin ℓ, if v j then x j else 0 with hσ
  set U : Finset ℤ := (S ×ˢ (univ : Finset (Fin ℓ → Bool))).image fun q => q.1 + σ q.2
  set Λ := levyConc p (fun j : Fin ℓ => (x j : ℝ)) T
  set w := wWeight (fun _ : Fin ℓ => p)
  have hw : ∀ v, 0 ≤ w v := wWeight_nonneg (isProbVec_const hp₀ hp₁)
  have h₁ : ∀ v : Fin ℓ → Bool,
      ∑ t ∈ S, f (t + σ v) = ∑ u ∈ U, if u - σ v ∈ S then f u else 0 := by
    intro v
    rw [← sum_filter]
    refine sum_nbij' (fun t => t + σ v) (fun u => u - σ v) (fun t ht => ?_) (fun u hu => ?_)
      (fun t _ => add_sub_cancel_right t (σ v)) (fun u _ => sub_add_cancel u (σ v))
      (fun t _ => rfl)
    · rw [mem_filter, add_sub_cancel_right]
      exact ⟨mem_image.2 ⟨(t, v), mem_product.2 ⟨ht, mem_univ v⟩, rfl⟩, ht⟩
    · exact (mem_filter.1 hu).2
  have h₂ : ∀ u : ℤ, ∑ v, w v * (if u - σ v ∈ S then 1 else 0) ≤ Λ := by
    intro u
    refine le_trans ?_ (smallBall_le_levyConc hp₀ hp₁ _ (u - c) T)
    unfold smallBall bernProb wProb
    refine sum_le_sum fun v _ => ?_
    split_ifs with h
    · have hbs : bsum (fun j : Fin ℓ => (x j : ℝ)) v = σ v := by
        simp [bsum, hσ, Int.cast_sum, apply_ite]
      have hmem : v ∈ {v | |bsum (fun j : Fin ℓ => (x j : ℝ)) v - (u - c)| ≤ T} := by
        have := hS _ h
        simp only [Set.mem_ofPred_eq, hbs]
        rw [show (σ v : ℝ) - (u - c) = -(((u - σ v : ℤ) : ℝ) - c) by push_cast; ring, abs_neg]
        exact this
      rw [Set.indicator_of_mem hmem, mul_one]
    · rw [mul_zero]
      exact Set.indicator_nonneg (fun v _ => hw v) v
  have hΛ : 0 ≤ Λ := levyConc_nonneg hp₀ hp₁ _ _
  calc ∑ t ∈ S, averaged p f x ℓ t
      = ∑ v, w v * ∑ t ∈ S, f (t + σ v) := by
        simp_rw [averaged_eq_sum, mul_sum]
        exact sum_comm
    _ = ∑ u ∈ U, f u * ∑ v, w v * (if u - σ v ∈ S then 1 else 0) := by
        simp_rw [h₁, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ u ∈ U, f u * Λ :=
        sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h₂ u) (hf.nonneg u)
    _ = Λ * ∑ u ∈ U, f u := by rw [mul_sum]; exact sum_congr rfl fun u _ => mul_comm _ _
    _ ≤ Λ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hΛ
        rw [← hf.tsum_eq_one]
        exact hf.summable.sum_le_tsum U fun u _ => hf.nonneg u
    _ = Λ := mul_one Λ

/-- **Lemma 4.4 of the paper** for a finite set: the mass of `averaged p f (extZ x) ℓ` on a
set within distance `T ≥ N` of a point is at most `C T / (N √(δ₀ n p))`. -/
theorem exists_sum_averaged_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (p δ₀ δ K : ℝ) (n N ℓ : ℕ) (A : Fin n → Finset ℤ) (f : ℤ → ℝ)
      (x : Fin n → ℤ), 0 < p → p ≤ 1 / 2 → δ₀ ≤ δ → δ₀ ≤ 1 → 1 ≤ δ₀ * n → δ₀ * n < ℓ →
      1 ≤ N → IsAdmissible N n K δ A → IsProbMass f → x ∈ Fintype.piFinset A →
      ∀ (S : Finset ℤ) (c T : ℝ), (N : ℝ) ≤ T → (∀ t ∈ S, |(t : ℝ) - c| ≤ T) →
        ∑ t ∈ S, averaged p f (extZ x) ℓ t ≤ C * T / (N * Real.sqrt (δ₀ * n * p)) := by
  obtain ⟨C₀, hC₀, hLKR⟩ := levyConc_le_of_large_coords.{0}
  refine ⟨C₀ * Real.sqrt 2, by positivity, ?_⟩
  intro p δ₀ δ K n N ℓ A f x hp₀ hp₁ hδ₀δ hδ₀1 hδ₀n hδ₀ℓ hN hA hf hx S c T hNT hS
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hX0 : 0 ≤ δ₀ * n := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT : 0 < T := by linarith
  set m := ⌊δ₀ * n⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.le_floor (by simpa using hδ₀n)
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmX : (m : ℝ) ≤ δ₀ * n := Nat.floor_le hX0
  have hmℓ : m ≤ ℓ := by exact_mod_cast hmX.trans hδ₀ℓ.le
  have hmn : (m : ℝ) ≤ n := hmX.trans (by nlinarith)
  have hm2 : δ₀ * n ≤ 2 * m := by linarith [Nat.lt_floor_add_one (δ₀ * n)]
  set s : Finset (Fin ℓ) := univ.map (Fin.castLEEmb hmℓ) with hs
  have hscard : s.card = m := by simp [hs]
  have hsne : s.Nonempty := by rw [← card_pos, hscard]; omega
  have hlarge : ∀ j ∈ s, (N : ℝ) ≤ |(extZ x j : ℝ)| := by
    intro j hj
    obtain ⟨i, -, rfl⟩ := mem_map.1 hj
    have him : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast i.2
    have hi : (i : ℕ) < n := by exact_mod_cast (show ((i : ℕ) : ℝ) < n by linarith)
    have hval : ((Fin.castLEEmb hmℓ i : Fin ℓ) : ℕ) = i := rfl
    simp only [extZ, hval, dite_eq_left hi]
    have hsmall : (((⟨i, hi⟩ : Fin n) : ℕ) : ℝ) + 1 ≤ δ * n :=
      him.trans (hmX.trans (mul_le_mul_of_nonneg_right hδ₀δ hn0))
    have := hA.lt_abs hsmall (Fintype.mem_piFinset.1 hx ⟨i, hi⟩)
    exact_mod_cast this.le
  have hlev := hLKR (Fin ℓ) p hp₀ hp₁ (fun j => (extZ x j : ℝ)) s N (by positivity) hsne hlarge
    T hNT
  have hsum := sum_averaged_le_levyConc hp₀.le (by linarith) hf (extZ x) ℓ S c T hS
  refine hsum.trans (hlev.trans ?_)
  rw [hscard]
  have hb : 0 < Real.sqrt (p * m) := Real.sqrt_pos.2 (by positivity)
  have ha : 0 < Real.sqrt (δ₀ * n * p) := Real.sqrt_pos.2 (by nlinarith)
  have hab : Real.sqrt (δ₀ * n * p) ≤ Real.sqrt 2 * Real.sqrt (p * m) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc C₀ * T * (N * Real.sqrt (δ₀ * n * p))
      = (C₀ * T * N) * Real.sqrt (δ₀ * n * p) := by ring
    _ ≤ (C₀ * T * N) * (Real.sqrt 2 * Real.sqrt (p * m)) :=
        mul_le_mul_of_nonneg_left hab (by positivity)
    _ = C₀ * Real.sqrt 2 * T * (N * Real.sqrt (p * m)) := by ring

/-- **Lemma 4.4 of the paper**, first part. If at least `δ₀ n` leading coordinates of `x`
exceed `N` in absolute value and more than `δ₀ n` steps are averaged, then `averaged p f (extZ x) ℓ`
has mass at most `C / √(δ₀ n p)` on every integer interval of length at most `N`. -/
theorem sum_Ico_averaged_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (p δ₀ δ K : ℝ) (n N ℓ : ℕ) (A : Fin n → Finset ℤ) (f : ℤ → ℝ)
      (x : Fin n → ℤ), 0 < p → p ≤ 1 / 2 → 0 < δ₀ → δ₀ ≤ δ → δ₀ ≤ 1 → 1 ≤ δ₀ * n →
      δ₀ * n < ℓ → 1 ≤ N → IsAdmissible N n K δ A → IsProbMass f → x ∈ Fintype.piFinset A →
      ∀ (a : ℤ) (k : ℕ), k ≤ N →
        ∑ t ∈ Ico a (a + k), averaged p f (extZ x) ℓ t ≤ C / Real.sqrt (δ₀ * n * p) := by
  obtain ⟨C, hC, h⟩ := exists_sum_averaged_le
  refine ⟨C, hC, ?_⟩
  intro p δ₀ δ K n N ℓ A f x hp₀ hp₁ _ hδ₀δ hδ₀1 hδ₀n hδ₀ℓ hN hA hf hx a k hk
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := h p δ₀ δ K n N ℓ A f x hp₀ hp₁ hδ₀δ hδ₀1 hδ₀n hδ₀ℓ hN hA hf hx (Ico a (a + k))
    (a + k / 2) N le_rfl fun t ht => by
      rw [mem_Ico] at ht
      have h₁ : (a : ℝ) ≤ t := by exact_mod_cast ht.1
      have h₂ : (t : ℝ) < a + k := by exact_mod_cast ht.2
      rw [abs_le]
      constructor <;> linarith
  rwa [mul_comm C, mul_div_mul_left _ _ hN0] at key

/-- **Lemma 4.4 of the paper**, second part: under the same assumptions, the mass on an
integer interval of length `k ≥ N` is at most `C k / (√(δ₀ n p) N)`. -/
theorem sum_Ico_averaged_le_long :
    ∃ C : ℝ, 0 < C ∧ ∀ (p δ₀ δ K : ℝ) (n N ℓ : ℕ) (A : Fin n → Finset ℤ) (f : ℤ → ℝ)
      (x : Fin n → ℤ), 0 < p → p ≤ 1 / 2 → 0 < δ₀ → δ₀ ≤ δ → δ₀ ≤ 1 → 1 ≤ δ₀ * n →
      δ₀ * n < ℓ → 1 ≤ N → IsAdmissible N n K δ A → IsProbMass f → x ∈ Fintype.piFinset A →
      ∀ (a : ℤ) (k : ℕ), N ≤ k →
        ∑ t ∈ Ico a (a + k), averaged p f (extZ x) ℓ t ≤
          C * k / (Real.sqrt (δ₀ * n * p) * N) := by
  obtain ⟨C, hC, h⟩ := exists_sum_averaged_le
  refine ⟨C, hC, ?_⟩
  intro p δ₀ δ K n N ℓ A f x hp₀ hp₁ _ hδ₀δ hδ₀1 hδ₀n hδ₀ℓ hN hA hf hx a k hk
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := h p δ₀ δ K n N ℓ A f x hp₀ hp₁ hδ₀δ hδ₀1 hδ₀n hδ₀ℓ hN hA hf hx (Ico a (a + k))
    (a + k / 2) k hk' fun t ht => by
      rw [mem_Ico] at ht
      have h₁ : (a : ℝ) ≤ t := by exact_mod_cast ht.1
      have h₂ : (t : ℝ) < a + k := by exact_mod_cast ht.2
      rw [abs_le]
      constructor <;> linarith
  rwa [mul_comm (N : ℝ)] at key

/-- The point `t` decays at (`0`-based) step `k` at level `θ`. -/
def DecaysAt (p : ℝ) (f : ℤ → ℝ) (x : ℕ → ℤ) (θ : ℝ) (k : ℕ) (t : ℤ) : Prop :=
  averaged p f x k (t + x k) ≤ θ ∧ averaged p f x k (t - x k) ≤ θ

/-- The descendant sequence `t_k = t - ∑_{j<k} v_j x_j` of the paper. -/
def descendant (x : ℕ → ℤ) (v : ℕ → Bool) (t : ℤ) : ℕ → ℤ
  | 0 => t
  | k + 1 => descendant x v t k - if v k then x k else 0

/-- The non-decay count threshold of Lemma 4.6 of the paper. -/
noncomputable def nondecayBound (p ε : ℝ) (n : ℕ) : ℝ :=
  -(n * Real.log ((1 - p + ε) / (1 - p + ε / 2))) / (2 * Real.log (1 - p + ε / 2))

/-- One averaging step, unfolded. -/
private theorem averaged_succ (p : ℝ) (f : ℤ → ℝ) (x : ℕ → ℤ) (k : ℕ) (t : ℤ) :
    averaged p f x (k + 1) t = (1 - p) * averaged p f x k t + p * averaged p f x k (t + x k) :=
  rfl

/-- `descendant x v t k` only depends on `x j` and `v j` for `j < k`. -/
theorem descendant_congr {x y : ℕ → ℤ} {v w : ℕ → Bool} (t : ℤ) {k : ℕ}
    (hx : ∀ j < k, x j = y j) (hv : ∀ j < k, v j = w j) :
    descendant x v t k = descendant y w t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [descendant]
    rw [ih (fun j hj => hx j (by omega)) (fun j hj => hv j (by omega)), hx k (by omega),
      hv k (by omega)]

/-- Closed form of the descendant sequence. -/
theorem descendant_eq (x : ℕ → ℤ) (v : ℕ → Bool) (t : ℤ) (k : ℕ) :
    descendant x v t k = t - ∑ j ∈ range k, if v j then x j else 0 := by
  induction k with
  | zero => simp [descendant]
  | succ k ih => rw [descendant, ih, sum_range_succ]; ring

/-- Backward construction of Lemma 4.6 of the paper: every point `t` is the `m`-th element of a
descendant sequence along which the averaged functions do not decrease. -/
theorem exists_descendant_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (f : ℤ → ℝ) (x : ℕ → ℤ)
    (m : ℕ) (t : ℤ) : ∃ (v : ℕ → Bool) (t₀ : ℤ), descendant x v t₀ m = t ∧
      ∀ k < m, averaged p f x (k + 1) (descendant x v t₀ (k + 1)) ≤
        averaged p f x k (descendant x v t₀ k) := by
  induction m generalizing t with
  | zero => exact ⟨fun _ => false, t, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ m ih =>
    obtain ⟨b, hb⟩ : ∃ b : Bool, averaged p f x (m + 1) t ≤
        averaged p f x m (t + if b then x m else 0) := by
      rw [averaged_succ]
      by_cases h : averaged p f x m t ≤ averaged p f x m (t + x m)
      · exact ⟨true, by simp only [↓reduceIte]; nlinarith⟩
      · have h' := lt_of_not_ge h
        exact ⟨false, by simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; nlinarith⟩
    obtain ⟨v, t₀, hv, hmono⟩ := ih (t + if b then x m else 0)
    have hdesc : ∀ k ≤ m, descendant x (fun j => if j = m then b else v j) t₀ k =
        descendant x v t₀ k := fun k hk =>
      descendant_congr t₀ (fun _ _ => rfl) fun j hj => by
        simp [Nat.ne_of_lt (lt_of_lt_of_le hj hk)]
    have hlast : descendant x (fun j => if j = m then b else v j) t₀ (m + 1) = t := by
      rw [descendant, hdesc m le_rfl, hv]
      simp only [↓reduceIte]
      ring
    refine ⟨fun j => if j = m then b else v j, t₀, hlast, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · rw [hdesc (k + 1) hk, hdesc k hk.le]
      exact hmono k hk
    · subst hk
      rw [hlast, hdesc k le_rfl, hv]
      exact hb

/-- A nonincreasing sequence that drops by the factor `ρ` at every step of `P` has dropped by
`ρ ^ #P` overall. -/
private theorem le_pow_card_filter_mul {a : ℕ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (P : ℕ → Prop)
    [DecidablePred P] (ℓ : ℕ) (h₁ : ∀ k < ℓ, a (k + 1) ≤ a k)
    (h₂ : ∀ k < ℓ, P k → a (k + 1) ≤ ρ * a k) :
    a ℓ ≤ ρ ^ #{k ∈ range ℓ | P k} * a 0 := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have ih' := ih (fun k hk => h₁ k (by omega)) (fun k hk => h₂ k (by omega))
    rw [range_add_one, filter_insert]
    by_cases hP : P ℓ
    · rw [ite_eq_left hP, card_insert_of_notMem (by simp), pow_succ]
      calc a (ℓ + 1) ≤ ρ * a ℓ := h₂ ℓ (by omega) hP
        _ ≤ ρ * (ρ ^ #{k ∈ range ℓ | P k} * a 0) := mul_le_mul_of_nonneg_left ih' hρ
        _ = _ := by ring
    · rw [ite_eq_right hP]
      exact (h₁ ℓ (by omega)).trans ih'

open Classical in
/-- **Lemma 4.6 of the paper**, with the endpoint of the descendant sequence prescribed: if
`averaged p f x ℓ t` exceeds both `L / (N √n)` and `(1 - p + ε) ^ ℓ F`, then some descendant
sequence ending at `t` fails to decay at more than `nondecayBound p ε n` steps.

When `v k` is `true` the paper's two weights swap, and a decaying step only gives the factor
`p + (1 - p) ε / (2 p)`; this is still at most `1 - p + ε / 2` because `p ≤ 1 / 2` and
`ε < 2 p`. -/
theorem exists_many_nondecay_of_lt {p ε L F : ℝ} {n ℓ N : ℕ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (hε₀ : 0 < ε) (hε₁ : ε < p) (hℓ : (n : ℝ) / 2 ≤ ℓ)
    {f : ℤ → ℝ} (hf : IsProbMass f) (hF : ∀ t, f t ≤ F) (x : ℕ → ℤ) (t : ℤ)
    (ht : max (L / (N * Real.sqrt n)) ((1 - p + ε) ^ ℓ * F) < averaged p f x ℓ t) :
    ∃ (v : ℕ → Bool) (t₀ : ℤ), descendant x v t₀ ℓ = t ∧ nondecayBound p ε n ≤
      #{k ∈ range ℓ | ¬ DecaysAt p f x (ε * L / (2 * p) / (N * Real.sqrt n)) k
        (descendant x v t₀ k)} := by
  obtain ⟨v, t₀, hv, hmono⟩ := exists_descendant_le hp₀.le (by linarith) f x ℓ t
  refine ⟨v, t₀, hv, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ k, a k = averaged p f x k (descendant x v t₀ k) :=
    ⟨_, fun _ => rfl⟩
  set τ := L / (N * Real.sqrt n) with hτdef
  set θ := ε * L / (2 * p) / (N * Real.sqrt n) with hθdef
  set u := ε / (2 * p) with hudef
  have hF0 : 0 ≤ F := (hf.nonneg 0).trans (hF 0)
  have hα : 0 < 1 - p + ε := by linarith
  have haℓ : a ℓ = averaged p f x ℓ t := by rw [ha, hv]
  have hτ : τ < a ℓ := (le_max_left _ _).trans_lt (haℓ ▸ ht)
  have hαℓ : (1 - p + ε) ^ ℓ * F < a ℓ := (le_max_right _ _).trans_lt (haℓ ▸ ht)
  have hmono' : ∀ k < ℓ, a (k + 1) ≤ a k := fun k hk => by rw [ha, ha]; exact hmono k hk
  have hge : ∀ k ≤ ℓ, a ℓ ≤ a k := by
    have key : ∀ d k, k + d ≤ ℓ → a (k + d) ≤ a k := by
      intro d
      induction d with
      | zero => intro k _; exact le_rfl
      | succ d ih =>
        intro k hk
        exact (hmono' (k + d) (by omega)).trans (ih k (by omega))
    intro k hk
    have := key (ℓ - k) k (by omega)
    rwa [Nat.add_sub_cancel' hk] at this
  have hpos : 0 < a ℓ := lt_of_le_of_lt (by positivity) hαℓ
  have hu0 : 0 < u := by positivity
  have hpu : p * u = ε / 2 := by rw [hudef]; field_simp
  have hu1 : u ≤ 1 := by rw [hudef, div_le_one (by positivity)]; linarith
  have hθ : θ = u * τ := by rw [hθdef, hudef, hτdef]; ring
  have hdec : ∀ k < ℓ, DecaysAt p f x θ k (descendant x v t₀ k) →
      a (k + 1) ≤ (1 - p + ε / 2) * a k := by
    intro k hk hd
    have hak : 0 < a k := hpos.trans_le (hge k hk.le)
    have hθk : θ ≤ u * a k := by
      rw [hθ]; exact mul_le_mul_of_nonneg_left (hτ.le.trans (hge k hk.le)) hu0.le
    obtain ⟨h₁, h₂⟩ := hd
    rw [ha, ha] at *
    rw [show descendant x v t₀ (k + 1) = descendant x v t₀ k - if v k then x k else 0 from rfl,
      averaged_succ]
    generalize descendant x v t₀ k = s at *
    generalize averaged p f x k = g at *
    have hpθ : p * (u * g s) = ε / 2 * g s := by rw [← mul_assoc, hpu]
    cases v k
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
      nlinarith [mul_le_mul_of_nonneg_left (h₁.trans hθk) hp₀.le]
    · simp only [↓reduceIte, sub_add_cancel]
      have hcoef : (1 - p) * u + p ≤ 1 - p + ε / 2 := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - 2 * p by linarith) (sub_nonneg.mpr hu1)]
      nlinarith [mul_le_mul_of_nonneg_left (h₂.trans hθk) (show (0 : ℝ) ≤ 1 - p by linarith),
        mul_le_mul_of_nonneg_right hcoef hak.le]
  have hρ0 : 0 < 1 - p + ε / 2 := by linarith
  have hρ1 : 1 - p + ε / 2 < 1 := by linarith
  have hρα : 1 - p + ε / 2 < 1 - p + ε := by linarith
  have hchain := le_pow_card_filter_mul hρ0.le
    (fun k => DecaysAt p f x θ k (descendant x v t₀ k)) ℓ hmono' hdec
  have hcount := card_filter_add_card_filter_not (s := range ℓ)
    (fun k => DecaysAt p f x θ k (descendant x v t₀ k))
  rw [card_range] at hcount
  set c := #{k ∈ range ℓ | DecaysAt p f x θ k (descendant x v t₀ k)}
  set w := #{k ∈ range ℓ | ¬ DecaysAt p f x θ k (descendant x v t₀ k)}
  have ha0 : a 0 ≤ F := by rw [ha]; exact hF _
  have hle : (1 - p + ε) ^ ℓ * F < (1 - p + ε / 2) ^ c * F :=
    hαℓ.trans_le (hchain.trans (mul_le_mul_of_nonneg_left ha0 (by positivity)))
  have hFpos : 0 < F := by
    rcases hF0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hle; simp at hle
  have hlt : (1 - p + ε) ^ ℓ < (1 - p + ε / 2) ^ c := lt_of_mul_lt_mul_right hle hFpos.le
  have hlog : ℓ * Real.log (1 - p + ε) < c * Real.log (1 - p + ε / 2) := by
    rw [← Real.log_pow, ← Real.log_pow]; exact Real.log_lt_log (by positivity) hlt
  have hlρ : Real.log (1 - p + ε / 2) < 0 := Real.log_neg hρ0 hρ1
  have hlαρ : Real.log (1 - p + ε / 2) < Real.log (1 - p + ε) := Real.log_lt_log hρ0 hρα
  have hcw : (c : ℝ) + w = ℓ := by exact_mod_cast hcount
  unfold nondecayBound
  rw [Real.log_div hα.ne' hρ0.ne', div_le_iff_of_neg (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ 2 * ℓ by linarith)
    (sub_nonneg.mpr hlαρ.le)]

open Classical in
/-- **Lemma 4.6 of the paper** (deterministic, for a fixed realization `x`): if
`averaged p f x ℓ` exceeds both `L / (N √n)` and `(1 - p + ε) ^ ℓ F` somewhere, then some
descendant sequence fails to decay at more than `nondecayBound p ε n` steps. -/
theorem exists_many_nondecay {p ε L F : ℝ} {n ℓ N : ℕ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (hε₀ : 0 < ε) (hε₁ : ε < p) (_hL : 0 < L) (_hN : 1 ≤ N) (hℓ : (n : ℝ) / 2 ≤ ℓ)
    {f : ℤ → ℝ} (hf : IsProbMass f) (hF : ∀ t, f t ≤ F) (x : ℕ → ℤ)
    (hbig : ∃ t, max (L / (N * Real.sqrt n)) ((1 - p + ε) ^ ℓ * F) < averaged p f x ℓ t) :
    ∃ (v : ℕ → Bool) (t₀ : ℤ), nondecayBound p ε n ≤
      #{k ∈ range ℓ | ¬ DecaysAt p f x (ε * L / (2 * p) / (N * Real.sqrt n)) k
        (descendant x v t₀ k)} := by
  obtain ⟨t, ht⟩ := hbig
  obtain ⟨v, t₀, -, h⟩ :=
    exists_many_nondecay_of_lt (L := L) (N := N) hp₀ hp₁ hε₀ hε₁ hℓ hf hF x t ht
  exact ⟨v, t₀, h⟩

/-- Admissible sets are origin-symmetric, so their elements have absolute value below `n N`. -/
private theorem isAdmissible_abs_lt_mul {N n : ℕ} {K δ : ℝ} {A : Fin n → Finset ℤ}
    (hA : IsAdmissible N n K δ A) {i : Fin n} {z : ℤ} (hz : z ∈ A i) : |z| < n * N := by
  have hneg : -z ∈ A i := by
    by_cases h : ((i : ℕ) + 1 : ℝ) ≤ δ * n
    · obtain ⟨a, b, -, -, hAi⟩ := hA.small_coord i h
      rw [hAi, mem_union, mem_Icc, mem_Icc] at hz ⊢
      omega
    · obtain ⟨R, -, hAi⟩ := hA.large_coord i (lt_of_not_ge h)
      rw [hAi, mem_Icc] at hz ⊢
      omega
  exact abs_lt.2 ⟨by linarith [hA.lt_mul i _ hneg], hA.lt_mul i z hz⟩

private theorem abs_extZ_le {N n : ℕ} {K δ : ℝ} {A : Fin n → Finset ℤ}
    (hA : IsAdmissible N n K δ A) {y : Fin n → ℤ} (hy : y ∈ Fintype.piFinset A) (j : ℕ) :
    |extZ y j| ≤ n * N := by
  unfold extZ
  split_ifs with h
  · exact (isAdmissible_abs_lt_mul hA (Fintype.mem_piFinset.1 hy ⟨j, h⟩)).le
  · simp only [abs_zero]; positivity

/-- The start of a descendant sequence ending where `averaged` exceeds `τ` lies within
`2 n² N` of a point where `f` exceeds `τ`. -/
private theorem exists_lt_abs_sub_le {p τ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {f : ℤ → ℝ}
    {n N ℓ : ℕ} {K δ : ℝ} {A : Fin n → Finset ℤ} (hA : IsAdmissible N n K δ A)
    {y : Fin n → ℤ} (hy : y ∈ Fintype.piFinset A) (hℓn : ℓ ≤ n) {v : ℕ → Bool} {t t₀ : ℤ}
    (hv : descendant (extZ y) v t₀ ℓ = t) (ht : τ < averaged p f (extZ y) ℓ t) :
    ∃ u, τ < f u ∧ |t₀ - u| ≤ 2 * (n * (n * N)) := by
  rw [averaged_eq_sum] at ht
  obtain ⟨w, -, hw⟩ := exists_lt_of_sum_lt (s := univ)
    (f := fun w : Fin ℓ → Bool => wWeight (fun _ => p) w * τ)
    (g := fun w => wWeight (fun _ => p) w * f (t + ∑ j : Fin ℓ, if w j then extZ y j else 0))
    (by rw [← sum_mul, sum_wWeight, one_mul]; exact ht)
  refine ⟨_, lt_of_mul_lt_mul_left hw (wWeight_nonneg (isProbVec_const hp₀ hp₁) w), ?_⟩
  have hite : ∀ (b : Bool) (j : ℕ), |(if b then extZ y j else 0)| ≤ n * N := by
    intro b j
    split_ifs
    · exact abs_extZ_le hA hy j
    · simp only [abs_zero]; positivity
  have h₁ : |∑ j ∈ range ℓ, (if v j then extZ y j else 0)| ≤ ℓ * (n * N) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun j _ => hite (v j) j).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have h₂ : |∑ j : Fin ℓ, (if w j then extZ y j else 0)| ≤ ℓ * (n * N) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun j _ => hite (w j) j).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hℓ : (ℓ : ℤ) * (n * N) ≤ n * (n * N) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hℓn) (by positivity)
  rw [← hv, descendant_eq]
  set X := ∑ j ∈ range ℓ, (if v j then extZ y j else 0)
  set Y := ∑ j : Fin ℓ, (if w j then extZ y j else 0)
  rw [show t₀ - (t₀ - X + Y) = X - Y by ring]
  linarith [abs_sub X Y]

private theorem finite_lt_of_isProbMass {f : ℤ → ℝ} (hf : IsProbMass f) {τ : ℝ} (hτ : 0 < τ) :
    {u | τ < f u}.Finite :=
  (Filter.eventually_cofinite.1
    (hf.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds hτ))).subset
    fun _ hu => not_lt.2 (le_of_lt hu)

private theorem card_filter_lt_mul_le {S : Finset ℤ} {g : ℤ → ℝ} (hg : ∀ z, 0 ≤ g z) (θ : ℝ) :
    (#{z ∈ S | θ < g z} : ℝ) * θ ≤ ∑ z ∈ S, g z :=
  calc (#{z ∈ S | θ < g z} : ℝ) * θ = ∑ z ∈ S with θ < g z, θ := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ S with θ < g z, g z := sum_le_sum fun z hz => (mem_filter.1 hz).2.le
    _ ≤ ∑ z ∈ S, g z := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ => hg z

private theorem sum_le_of_isLongIntervalUnion {N : ℕ} {S : Finset ℤ}
    (hS : IsLongIntervalUnion N S) (g : ℤ → ℝ) {κ : ℝ}
    (h : ∀ a b : ℤ, N ≤ #(Icc a b) → ∑ z ∈ Icc a b, g z ≤ κ * #(Icc a b)) :
    ∑ z ∈ S, g z ≤ κ * #S := by
  obtain ⟨J, hJN, hJd, rfl⟩ := hS
  rw [sum_biUnion hJd, card_biUnion hJd, Nat.cast_sum, mul_sum]
  exact sum_le_sum fun ab hab => h ab.1 ab.2 (hJN ab hab)

private theorem sum_shift_le_of_isLongIntervalUnion {N : ℕ} {S : Finset ℤ}
    (hS : IsLongIntervalUnion N S) (g : ℤ → ℝ) (s : ℤ) {κ : ℝ}
    (h : ∀ (U : Finset ℤ) (c T : ℝ), (N : ℝ) ≤ T → (∀ t ∈ U, |(t : ℝ) - c| ≤ T) →
      ∑ t ∈ U, g t ≤ κ * T) :
    ∑ z ∈ S, g (s + z) ≤ κ * #S ∧ ∑ z ∈ S, g (s - z) ≤ κ * #S := by
  have hdist : ∀ a b z : ℤ, z ∈ Icc a b → |((z - a : ℤ) : ℝ)| ≤ #(Icc a b) := by
    intro a b z hz
    rw [mem_Icc] at hz
    have h₁ : 0 ≤ z - a := by omega
    have h₂ : z - a ≤ (#(Icc a b) : ℤ) := by rw [Int.card_Icc]; omega
    rw [abs_of_nonneg (by exact_mod_cast h₁)]
    exact_mod_cast h₂
  constructor
  · refine sum_le_of_isLongIntervalUnion hS _ fun a b hN => ?_
    have e : ∑ z ∈ Icc a b, g (s + z) = ∑ t ∈ (Icc a b).image (fun z => s + z), g t :=
      (sum_image fun _ _ _ _ h => add_left_cancel h).symm
    rw [e]
    refine h _ ((s + a : ℤ) : ℝ) _ (by exact_mod_cast hN) fun t ht => ?_
    obtain ⟨z, hz, rfl⟩ := mem_image.1 ht
    rw [show ((s + z : ℤ) : ℝ) - ((s + a : ℤ) : ℝ) = ((z - a : ℤ) : ℝ) by push_cast; ring]
    exact hdist a b z hz
  · refine sum_le_of_isLongIntervalUnion hS _ fun a b hN => ?_
    have e : ∑ z ∈ Icc a b, g (s - z) = ∑ t ∈ (Icc a b).image (fun z => s - z), g t :=
      (sum_image fun _ _ _ _ h => sub_right_injective h).symm
    rw [e]
    refine h _ ((s - a : ℤ) : ℝ) _ (by exact_mod_cast hN) fun t ht => ?_
    obtain ⟨z, hz, rfl⟩ := mem_image.1 ht
    rw [show ((s - z : ℤ) : ℝ) - ((s - a : ℤ) : ℝ) = -((z - a : ℤ) : ℝ) by push_cast; ring,
      abs_neg]
    exact hdist a b z hz

/-- Extend a Boolean vector by `false`. -/
private def boolExt {n : ℕ} (v : Fin n → Bool) : ℕ → Bool :=
  fun k => if h : k < n then v ⟨k, h⟩ else false

/-- Step `i < ℓ` of the descendant sequence of `t₀` along `v` does not decay. -/
private def NondecayEvent {n : ℕ} (p : ℝ) (f : ℤ → ℝ) (θ : ℝ) (ℓ : ℕ) (v : Fin n → Bool)
    (t₀ : ℤ) (i : Fin n) (y : Fin n → ℤ) : Prop :=
  (i : ℕ) < ℓ ∧ ¬ DecaysAt p f (extZ y) θ i (descendant (extZ y) (boolExt v) t₀ i)

private theorem dependsOnPrefix_nondecayEvent {n : ℕ} (p : ℝ) (f : ℤ → ℝ) (θ : ℝ) (ℓ : ℕ)
    (v : Fin n → Bool) (t₀ : ℤ) (i : Fin n) :
    DependsOnPrefix i (NondecayEvent p f θ ℓ v t₀ i) := by
  intro y z h
  have hk : ∀ k ≤ (i : ℕ), extZ y k = extZ z k := by
    intro k hk
    unfold extZ
    split_ifs with hkn
    · exact h _ hk
    · rfl
  unfold NondecayEvent DecaysAt
  rw [averaged_congr p f (fun k hk' => hk k hk'.le),
    descendant_congr t₀ (fun k hk' => hk k hk'.le) (fun _ _ => rfl), hk i le_rfl]

open Classical in
/-- **Proposition 4.5 of the paper** (rough decay; `L` depends on `M`): for `x` uniform on an
admissible set, `averaged p f (extZ x) ℓ` exceeds `max (L / (N √n)) ((1 - p + ε) ^ ℓ F)`
somewhere with probability at most `exp (-M n)`. -/
theorem card_rough_decay_le {M p δ ε : ℝ} (hM : 0 < M) (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hε₀ : 0 < ε) (hε₁ : ε < p) :
    ∃ L : ℝ, 0 < L ∧ ∃ n₀ : ℕ, ∀ (n ℓ N : ℕ) (K F : ℝ) (A : Fin n → Finset ℤ) (f : ℤ → ℝ),
      n₀ ≤ n → (n : ℝ) / 2 ≤ ℓ → ℓ ≤ n → 1 ≤ N → (N : ℝ) ≤ 2 ^ n →
      IsAdmissible N n K δ A → IsProbMass f → (∀ t, f t ≤ F) →
      (#{x ∈ Fintype.piFinset A | ∃ t, max (L / (N * Real.sqrt n)) ((1 - p + ε) ^ ℓ * F) <
          averaged p f (extZ x) ℓ t} : ℝ) ≤
        Real.exp (-(M * n)) * #(Fintype.piFinset A) := by
  classical
  obtain ⟨C₂, -, hB⟩ := exists_sum_averaged_le
  have hp1 : p ≤ 1 := by linarith
  have hρ0 : 0 < 1 - p + ε / 2 := by linarith
  have hρ1 : 1 - p + ε / 2 < 1 := by linarith
  have hρα : 1 - p + ε / 2 < 1 - p + ε := by linarith
  set c := nondecayBound p ε 1 with hcdef
  have hc : 0 < c := by
    have h₁ : 0 < Real.log ((1 - p + ε) / (1 - p + ε / 2)) :=
      Real.log_pos ((one_lt_div hρ0).2 hρα)
    have h₂ : Real.log (1 - p + ε / 2) < 0 := Real.log_neg hρ0 hρ1
    rw [hcdef, nondecayBound]
    exact div_pos_of_neg_of_neg (by simp only [Nat.cast_one, one_mul]; linarith) (by linarith)
  have hnb : ∀ m : ℕ, nondecayBound p ε m = c * m := by
    intro m; rw [hcdef]; unfold nondecayBound; push_cast; ring
  set δ₀ := min δ c / 4 with hδ₀def
  have hδ₀0 : 0 < δ₀ := by rw [hδ₀def]; exact div_pos (lt_min hδ₀ hc) (by norm_num)
  have hδ₀δ : δ₀ ≤ δ := by have := min_le_left δ c; rw [hδ₀def]; linarith
  have hδ₀1 : δ₀ ≤ 1 := hδ₀δ.trans hδ₁
  have hδ₀c : δ₀ ≤ c / 4 := by have := min_le_right δ c; rw [hδ₀def]; linarith
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  set B := 2 * (M + 4 + Real.log 16) / c with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hBc : B * c = 2 * (M + 4 + Real.log 16) := by rw [hBdef]; field_simp
  set Q := Real.exp (-B) with hQdef
  have hQ0 : 0 ≤ Q := (Real.exp_pos _).le
  have hsq : 0 < Real.sqrt (δ₀ * p) := Real.sqrt_pos.2 (by positivity)
  set L := max 1 (4 * p * C₂ * Real.exp B / (ε * Real.sqrt (δ₀ * p))) with hLdef
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLQ : 4 * p * C₂ ≤ Q * (ε * L * Real.sqrt (δ₀ * p)) := by
    have h₁ : 4 * p * C₂ * Real.exp B / (ε * Real.sqrt (δ₀ * p)) ≤ L := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at h₁
    have h₂ : Q * Real.exp B = 1 := by rw [hQdef, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc 4 * p * C₂ = 4 * p * C₂ * Real.exp B * Q := by
          rw [mul_assoc (4 * p * C₂), mul_comm (Real.exp B) Q, h₂, mul_one]
      _ ≤ L * (ε * Real.sqrt (δ₀ * p)) * Q := mul_le_mul_of_nonneg_right h₁ hQ0
      _ = Q * (ε * L * Real.sqrt (δ₀ * p)) := by ring
  refine ⟨L, by linarith, ⌈1 / δ₀ + 4 / c⌉₊ + 1, ?_⟩
  intro n ℓ N K F A f hn hℓ hℓn hN hN2 hA hf hF
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn' : 1 / δ₀ + 4 / c + 1 ≤ (n : ℝ) := by
    have h₁ := Nat.le_ceil (1 / δ₀ + 4 / c)
    have h₂ : ((⌈1 / δ₀ + 4 / c⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h₂
    linarith
  have h1δ : 0 < 1 / δ₀ := by positivity
  have h4c : 0 < 4 / c := by positivity
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hδ₀n : 1 ≤ δ₀ * n := by
    have : 1 / δ₀ ≤ n := by linarith
    rwa [div_le_iff₀ hδ₀0, mul_comm] at this
  have hcn : 4 ≤ c * n := by
    have : 4 / c ≤ n := by linarith
    rwa [div_le_iff₀ hc, mul_comm] at this
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  set θ := ε * L / (2 * p) / (N * Real.sqrt n) with hθdef
  set τ := L / (N * Real.sqrt n) with hτdef
  have hθ0 : 0 < θ := by positivity
  have hτ0 : 0 < τ := by positivity
  have hfin := finite_lt_of_isProbMass hf hτ0
  set Sf := hfin.toFinset with hSfdef
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = 2 * (n * (n * N)) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  set D : Finset ℤ := Sf.biUnion fun u => Icc (u - R) (u + R) with hDdef
  set I : Finset (Fin n) := univ.filter fun i => δ₀ * n < (i : ℕ) with hIdef
  set r := ⌈c * n / 2⌉₊ with hrdef
  -- every point of the event has a non-decaying descendant sequence started in `D`
  have hstepA : ∀ y ∈ Fintype.piFinset A,
      (∃ t, max τ ((1 - p + ε) ^ ℓ * F) < averaged p f (extZ y) ℓ t) →
      ∃ t₀ ∈ D, ∃ v : Fin n → Bool, r ≤ #{i ∈ I | NondecayEvent p f θ ℓ v t₀ i y} := by
    rintro y hy ⟨t, ht⟩
    obtain ⟨v, t₀, hv, hcount⟩ :=
      exists_many_nondecay_of_lt hp₀ hp₁ hε₀ hε₁ hℓ hf hF (extZ y) t ht
    refine ⟨t₀, ?_, fun i => v i, ?_⟩
    · obtain ⟨u, hu, hdist⟩ :=
        exists_lt_abs_sub_le hp₀.le hp1 hA hy hℓn hv ((le_max_left _ _).trans_lt ht)
      rw [abs_le] at hdist
      exact mem_biUnion.2 ⟨u, hfin.mem_toFinset.2 hu,
        mem_Icc.2 ⟨by linarith [hdist.1], by linarith [hdist.2]⟩⟩
    · rw [hnb] at hcount
      have h₁ : #{k ∈ range ℓ | ¬ DecaysAt p f (extZ y) θ k (descendant (extZ y) v t₀ k)} ≤
          #(univ.filter fun i : Fin n => NondecayEvent p f θ ℓ (fun i => v i) t₀ i y) := by
        rw [← card_map Fin.valEmbedding]
        refine card_le_card fun k hk => ?_
        rw [mem_filter, mem_range] at hk
        refine mem_map.2 ⟨⟨k, by omega⟩, mem_filter.2 ⟨mem_univ _, hk.1, ?_⟩, rfl⟩
        rw [descendant_congr t₀ (fun _ _ => rfl) (w := v) fun j hj => by
          simp [boolExt, show j < n by omega]]
        exact hk.2
      have h₂ : #(univ.filter fun i : Fin n => NondecayEvent p f θ ℓ (fun i => v i) t₀ i y) ≤
          #{i ∈ I | NondecayEvent p f θ ℓ (fun i => v i) t₀ i y} + (⌊δ₀ * n⌋₊ + 1) := by
        have hsub : (univ.filter fun i : Fin n => NondecayEvent p f θ ℓ (fun i => v i) t₀ i y) ⊆
            {i ∈ I | NondecayEvent p f θ ℓ (fun i => v i) t₀ i y} ∪
              univ.filter fun i : Fin n => ¬ δ₀ * n < (i : ℕ) := by
          intro i hi
          rw [mem_filter] at hi
          rw [mem_union]
          by_cases h : δ₀ * n < (i : ℕ)
          · exact Or.inl (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h⟩, hi.2⟩)
          · exact Or.inr (mem_filter.2 ⟨mem_univ _, h⟩)
        have h₃ : #(univ.filter fun i : Fin n => ¬ δ₀ * n < (i : ℕ)) ≤ ⌊δ₀ * n⌋₊ + 1 := by
          rw [← card_map Fin.valEmbedding, ← card_range (⌊δ₀ * n⌋₊ + 1)]
          refine card_le_card fun k hk => ?_
          obtain ⟨i, hi, rfl⟩ := mem_map.1 hk
          rw [mem_filter] at hi
          have := Nat.le_floor (not_lt.1 hi.2)
          rw [mem_range, Fin.valEmbedding_apply]
          omega
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
      have hfl : (⌊δ₀ * n⌋₊ : ℝ) ≤ δ₀ * n := Nat.floor_le (by positivity)
      have h₄ : c * n ≤ (#{i ∈ I | NondecayEvent p f θ ℓ (fun i => v i) t₀ i y} : ℝ) +
          (⌊δ₀ * n⌋₊ + 1) := by
        refine hcount.trans ?_
        exact_mod_cast h₁.trans h₂
      have h₅ : δ₀ * n ≤ c / 4 * n := mul_le_mul_of_nonneg_right hδ₀c hn0
      exact Nat.ceil_le.2 (by linarith)
  -- the conditional bound at one coordinate
  have hcond : ∀ (t₀ : ℤ) (v : Fin n → Bool), ∀ i ∈ I, ∀ y ∈ Fintype.piFinset A,
      (#{a ∈ A i | NondecayEvent p f θ ℓ v t₀ i (Function.update y i a)} : ℝ) ≤ Q * #(A i) := by
    intro t₀ v i hi y hy
    have hiI : δ₀ * n < (i : ℕ) := (mem_filter.1 hi).2
    by_cases hiℓ : (i : ℕ) < ℓ
    swap
    · rw [filter_false_of_mem fun a _ h => hiℓ h.1, card_empty, Nat.cast_zero]
      exact mul_nonneg hQ0 (Nat.cast_nonneg _)
    set g := averaged p f (extZ y) i with hg
    set s := descendant (extZ y) (boolExt v) t₀ i with hs
    have hg0 : ∀ z, 0 ≤ g z := (hf.averaged hp₀.le hp1 (extZ y) i).nonneg
    have hev : ∀ a, NondecayEvent p f θ ℓ v t₀ i (Function.update y i a) →
        θ < g (s + a) ∨ θ < g (s - a) := by
      rintro a ⟨-, h⟩
      have hk : ∀ k < (i : ℕ), extZ (Function.update y i a) k = extZ y k := by
        intro k hk
        unfold extZ
        split_ifs with hkn
        · exact Function.update_of_ne (ne_of_lt (show (⟨k, hkn⟩ : Fin n) < i from hk)) _ _
        · rfl
      have hi' : extZ (Function.update y i a) i = a := by
        simp only [extZ, dite_eq_left i.2, Fin.eta, Function.update_self]
      unfold DecaysAt at h
      rw [averaged_congr p f hk, descendant_congr t₀ hk (fun _ _ => rfl), hi'] at h
      rcases not_and_or.1 h with h | h
      · exact Or.inl (lt_of_not_ge h)
      · exact Or.inr (lt_of_not_ge h)
    have hsub : {a ∈ A i | NondecayEvent p f θ ℓ v t₀ i (Function.update y i a)} ⊆
        {a ∈ A i | θ < g (s + a)} ∪ {a ∈ A i | θ < g (s - a)} := by
      intro a ha
      rw [mem_filter] at ha
      rw [mem_union, mem_filter, mem_filter]
      rcases hev a ha.2 with h | h
      · exact Or.inl ⟨ha.1, h⟩
      · exact Or.inr ⟨ha.1, h⟩
    set κ := C₂ / (N * Real.sqrt (δ₀ * n * p)) with hκdef
    have hκ : ∀ (U : Finset ℤ) (c' T : ℝ), (N : ℝ) ≤ T → (∀ t ∈ U, |(t : ℝ) - c'| ≤ T) →
        ∑ t ∈ U, g t ≤ κ * T := by
      intro U c' T hT hU
      have := hB p δ₀ δ K n N i A f y hp₀ hp₁ hδ₀δ hδ₀1 hδ₀n hiI hN hA hf hy U c' T hT hU
      calc _ ≤ _ := this
        _ = κ * T := by rw [hκdef]; ring
    obtain ⟨hplus, hminus⟩ :=
      sum_shift_le_of_isLongIntervalUnion (hA.isLongIntervalUnion i) g s hκ
    have hm₁ := card_filter_lt_mul_le (S := A i) (g := fun a => g (s + a)) (fun _ => hg0 _) θ
    have hm₂ := card_filter_lt_mul_le (S := A i) (g := fun a => g (s - a)) (fun _ => hg0 _) θ
    have hsplit : Real.sqrt (δ₀ * n * p) = Real.sqrt (δ₀ * p) * Real.sqrt n := by
      rw [show δ₀ * n * p = δ₀ * p * n by ring, Real.sqrt_mul (by positivity)]
    have hκθ : 2 * κ ≤ Q * θ := by
      have e₁ : 2 * κ = 2 * C₂ / (N * (Real.sqrt (δ₀ * p) * Real.sqrt n)) := by
        rw [hκdef, hsplit]; ring
      have e₂ : Q * θ = Q * ε * L / (2 * p * (N * Real.sqrt n)) := by rw [hθdef]; ring
      rw [e₁, e₂, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hLQ (show (0 : ℝ) ≤ N * Real.sqrt n by positivity)]
    have hcast : (#{a ∈ A i | NondecayEvent p f θ ℓ v t₀ i (Function.update y i a)} : ℝ) ≤
        #{a ∈ A i | θ < g (s + a)} + #{a ∈ A i | θ < g (s - a)} := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have hA0 : (0 : ℝ) ≤ #(A i) := Nat.cast_nonneg _
    beta_reduce at hm₁ hm₂
    have key : ((#{a ∈ A i | θ < g (s + a)} : ℝ) + #{a ∈ A i | θ < g (s - a)}) * θ ≤
        (Q * #(A i)) * θ :=
      calc ((#{a ∈ A i | θ < g (s + a)} : ℝ) + #{a ∈ A i | θ < g (s - a)}) * θ
          = (#{a ∈ A i | θ < g (s + a)} : ℝ) * θ + #{a ∈ A i | θ < g (s - a)} * θ :=
            add_mul _ _ _
        _ ≤ κ * #(A i) + κ * #(A i) := add_le_add (hm₁.trans hplus) (hm₂.trans hminus)
        _ = 2 * κ * #(A i) := by ring
        _ ≤ Q * θ * #(A i) := mul_le_mul_of_nonneg_right hκθ hA0
        _ = Q * #(A i) * θ := by ring
    exact hcast.trans (le_of_mul_le_mul_right key hθ0)
  have hstepB : ∀ (t₀ : ℤ) (v : Fin n → Bool),
      (#{y ∈ Fintype.piFinset A | r ≤ #{i ∈ I | NondecayEvent p f θ ℓ v t₀ i y}} : ℝ) ≤
        ((#I).choose r : ℝ) * Q ^ r * #(Fintype.piFinset A) := fun t₀ v =>
    card_filter_many_le A _ (dependsOnPrefix_nondecayEvent p f θ ℓ v t₀) I hQ0 (hcond t₀ v) r
  have hcard : (#{x ∈ Fintype.piFinset A | ∃ t, max τ ((1 - p + ε) ^ ℓ * F) <
      averaged p f (extZ x) ℓ t} : ℝ) ≤ ∑ z ∈ D ×ˢ (univ : Finset (Fin n → Bool)),
        (#{y ∈ Fintype.piFinset A | r ≤ #{i ∈ I | NondecayEvent p f θ ℓ z.2 z.1 i y}} : ℝ) := by
    norm_cast
    refine (card_le_card fun y hy => ?_).trans card_biUnion_le
    rw [mem_filter] at hy
    obtain ⟨t₀, ht₀, v, hv⟩ := hstepA y hy.1 hy.2
    exact mem_biUnion.2 ⟨(t₀, v), mem_product.2 ⟨ht₀, mem_univ v⟩, mem_filter.2 ⟨hy.1, hv⟩⟩
  -- the arithmetic
  have hfinal : (#D : ℝ) * 2 ^ n * (2 ^ n * Q ^ r) ≤ Real.exp (-(M * n)) := by
    have hsqle : Real.sqrt n ≤ n := by
      have h := Real.sqrt_le_sqrt (show (n : ℝ) ≤ n ^ 2 by nlinarith only [hn1])
      rwa [Real.sqrt_sq hn0] at h
    have hSf1 : (#Sf : ℝ) * τ ≤ 1 := by
      calc (#Sf : ℝ) * τ = ∑ u ∈ Sf, τ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ Sf, f u := sum_le_sum fun u hu => (hfin.mem_toFinset.1 hu).le
        _ ≤ ∑' u, f u := hf.summable.sum_le_tsum _ fun u _ => hf.nonneg u
        _ = 1 := hf.tsum_eq_one
    have hSf2 : (#Sf : ℝ) ≤ N * n := by
      have e : (#Sf : ℝ) * L = (#Sf * τ) * (N * Real.sqrt n) := by
        rw [hτdef, mul_assoc, div_mul_cancel₀ _ (by positivity)]
      have h₁ : (#Sf : ℝ) * L ≤ N * Real.sqrt n := by
        rw [e]; exact mul_le_of_le_one_left (by positivity) hSf1
      calc (#Sf : ℝ) ≤ #Sf * L := le_mul_of_one_le_right (Nat.cast_nonneg _) hL1
        _ ≤ N * Real.sqrt n := h₁
        _ ≤ N * n := mul_le_mul_of_nonneg_left hsqle (Nat.cast_nonneg _)
    have hIcc : ∀ u : ℤ, (#(Icc (u - R) (u + R)) : ℤ) = 2 * R + 1 := by
      intro u; rw [Int.card_Icc]; omega
    have hD1 : (#D : ℝ) ≤ #Sf * (4 * n ^ 2 * N + 1) := by
      have h' : (#D : ℤ) ≤ ∑ u ∈ Sf, (#(Icc (u - R) (u + R)) : ℤ) := by
        exact_mod_cast card_biUnion_le
      rw [sum_congr rfl fun u _ => hIcc u, sum_const, nsmul_eq_mul] at h'
      have h₂ : ((#D : ℤ) : ℝ) ≤ ((#Sf * (2 * R + 1) : ℤ) : ℝ) := by exact_mod_cast h'
      rw [hR] at h₂
      push_cast at h₂
      linarith
    have hnN : (1 : ℝ) ≤ n ^ 2 * N := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn1) hN1
    have hN2' : (N : ℝ) ≤ 2 ^ n := hN2
    have hD2 : (#D : ℝ) ≤ 5 * n ^ 3 * 4 ^ n := by
      calc (#D : ℝ) ≤ #Sf * (4 * n ^ 2 * N + 1) := hD1
        _ ≤ (N * n) * (5 * n ^ 2 * N) :=
            mul_le_mul hSf2 (by linarith) (by positivity) (by positivity)
        _ = 5 * n ^ 3 * (N * N) := by ring
        _ ≤ 5 * n ^ 3 * (2 ^ n * 2 ^ n) := by gcongr
        _ = 5 * n ^ 3 * 4 ^ n := by rw [← mul_pow]; norm_num
    have h5 : 5 * (n : ℝ) ^ 3 ≤ Real.exp (4 * n) := by
      have := Real.pow_div_factorial_le_exp (4 * n) (by positivity) 3
      have e : (4 * (n : ℝ)) ^ 3 / (Nat.factorial 3 : ℝ) = 64 / 6 * n ^ 3 := by
        norm_num [Nat.factorial]; ring
      rw [e] at this
      linarith only [this, pow_nonneg hn0 3]
    have h16 : (16 : ℝ) ^ n = Real.exp (n * Real.log 16) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hQr : Q ^ r ≤ Real.exp (-((M + 4 + Real.log 16) * n)) := by
      rw [hQdef, ← Real.exp_nat_mul, Real.exp_le_exp]
      have hr : c * n / 2 ≤ r := Nat.le_ceil _
      have e : B * (c * n / 2) = (M + 4 + Real.log 16) * n := by
        rw [show B * (c * n / 2) = B * c * n / 2 by ring, hBc]; ring
      linarith only [mul_le_mul_of_nonneg_left hr hB0, e]
    calc (#D : ℝ) * 2 ^ n * (2 ^ n * Q ^ r) ≤ (5 * n ^ 3 * 4 ^ n) * 2 ^ n * (2 ^ n * Q ^ r) := by
          gcongr
      _ = 5 * n ^ 3 * 16 ^ n * Q ^ r := by
          rw [show (16 : ℝ) ^ n = 4 ^ n * 2 ^ n * 2 ^ n by rw [← mul_pow, ← mul_pow]; norm_num]
          ring
      _ ≤ Real.exp (4 * n) * 16 ^ n * Real.exp (-((M + 4 + Real.log 16) * n)) := by gcongr
      _ = Real.exp (-(M * n)) := by
          rw [h16, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hchoose : ((#I).choose r : ℝ) ≤ 2 ^ n := by
    have h₁ : (#I).choose r ≤ 2 ^ n := (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) ((card_filter_le _ _).trans (by simp)))
    exact_mod_cast h₁
  refine hcard.trans ?_
  calc ∑ z ∈ D ×ˢ (univ : Finset (Fin n → Bool)),
        (#{y ∈ Fintype.piFinset A | r ≤ #{i ∈ I | NondecayEvent p f θ ℓ z.2 z.1 i y}} : ℝ)
      ≤ ∑ z ∈ D ×ˢ (univ : Finset (Fin n → Bool)),
        ((#I).choose r : ℝ) * Q ^ r * #(Fintype.piFinset A) :=
        sum_le_sum fun z _ => hstepB z.1 z.2
    _ = (#D : ℝ) * 2 ^ n * (((#I).choose r : ℝ) * Q ^ r * #(Fintype.piFinset A)) := by
        rw [sum_const, card_product, card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (#D : ℝ) * 2 ^ n * (2 ^ n * Q ^ r * #(Fintype.piFinset A)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hchoose (pow_nonneg hQ0 r)) (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) n))
    _ = ((#D : ℝ) * 2 ^ n * (2 ^ n * Q ^ r)) * #(Fintype.piFinset A) := by ring
    _ ≤ Real.exp (-(M * n)) * #(Fintype.piFinset A) :=
        mul_le_mul_of_nonneg_right hfinal (Nat.cast_nonneg _)

end MathlibExt.Probability.RandomBernoulliMatrices
