/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Limits of extraction without an independent seed

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Proposition 6.11, p. 175. Vadhan establishes that a one-bit deterministic extractor is
constant on some source of min-entropy n−1. The exact event profile for finite alphabets, the
aligned minimax formula, and the attaining projection are proved here.
-/

@[expose] public section
namespace InformationTheory.SeedlessFiberObstruction
open Finset
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- **Capped source on a finite set.** For a positive integer $K$, a source has nonnegative
masses totaling one, none larger than $1/K$. This is the probability formulation of at least
$\log_2 K$ bits of min-entropy. At $K=0$ the displayed conditions are infeasible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, p. 173 (not read; unverified), and the description of $k$-sources on
$[N]$ by linear inequalities in the second proof of Lemma 6.10, p. 174 (not read; unverified),
with $K=2^k$. -/
def Capped (K : ℕ) (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x ∧ p x ≤ 1 / K) ∧ ∑ x, p x = 1

/-- **Event mass after a seedless map.** For a finite input type and a finite event $T$ in
the output, sum the input weights at every point mapping into $T$. Repeated output symbols
retain all their incoming mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169 (not read; unverified), for event probabilities $\Pr[X\in T]$,
applied to the output of a map as in the proof of Proposition 6.12, p. 175 (not read;
unverified). -/
def event (f : X → Y) (p : X → ℝ) (T : Finset Y) : ℝ :=
  ∑ x ∈ univ.filter (fun x ↦ f x ∈ T), p x

omit [Fintype Y] in
/-- **Largest possible mass of an output event.** For a deterministic map on a finite input type
and finite output event, let $b$ be the number of inputs in its preimage. For $1\le K\le |X|$, among
all sources with atom masses at most $1/K$, the maximum event probability is
$\min(b,K)/K$. It is attained by the uniform law on a set of exactly $K$ inputs, chosen for
this event. Other events may require a different maximizing set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Proposition 6.11, p. 175, constructs a source giving constant output for a one-bit map;
the maximum for every event and cap is proved here. -/
theorem event_capacity [DecidableEq X] (f : X → Y) (T : Finset Y) {K : ℕ}
    (hk : 0 < K) (hN : K ≤ Fintype.card X) :
    let U := univ.filter (fun x ↦ f x ∈ T)
    (∀ p, Capped K p → event f p T ≤ (min U.card K : ℕ) / (K : ℝ)) ∧
    ∃ A : Finset X, A.card = K ∧ Capped K (fun x ↦ if x ∈ A then 1 / (K : ℝ) else 0) ∧
      event f (fun x ↦ if x ∈ A then 1 / (K : ℝ) else 0) T = (min U.card K : ℕ) / (K : ℝ) := by
  classical
  intro U; have hK : (0 : ℝ) < K := by exact_mod_cast hk
  constructor
  · intro p hp
    have hmass : ∑ x ∈ U, p x ≤ 1 := hp.2 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun x _ _ ↦ (hp.1 x).1)
    have hb : ∑ x ∈ U, p x ≤ U.card / (K:ℝ) := by
      simpa [div_eq_mul_inv] using sum_le_sum (s := U) (fun x _ ↦ (hp.1 x).2)
    change ∑ x ∈ U, p x ≤ _; rcases le_total U.card K with h | h
    · rwa [min_eq_left h]
    · simpa [min_eq_right h,hK.ne'] using hmass
  · have sel : ∃ A : Finset X, A.card = K ∧ (U ∩ A).card = min U.card K := by
      by_cases h : K ≤ U.card
      · obtain ⟨A,hA,hc⟩ := exists_subset_card_eq h
        exact ⟨A,hc,by rw [inter_eq_right.mpr hA,hc,min_eq_right h]⟩
      · obtain ⟨A,hA,_,hc⟩ := exists_subsuperset_card_eq (subset_univ U) (by omega : U.card ≤ K)
          (by simpa using hN : K ≤ (univ : Finset X).card)
        exact ⟨A,hc,by rw [inter_eq_left.mpr hA,min_eq_left (by omega)]⟩
    obtain ⟨A,hA,hI⟩ := sel
    refine ⟨A,hA,⟨fun x ↦ ?_,?_⟩,?_⟩
    · by_cases hx : x ∈ A <;> simp [hx, hK.le]
    · simp [hA, hK.ne', div_eq_mul_inv]
    · change (∑ x ∈ U, if x ∈ A then 1/(K:ℝ) else 0) = _
      simp [hI,div_eq_mul_inv]

/-- **Sharp test for a deterministic extractor.** For finite input and nonempty finite
output types and $1\le K\le |X|$, the output of every capped source is within $e$ of uniform
on all events if and only if every event $T$ satisfies
$\min(|f^{-1}(T)|,K)/K-|T|/|Y|\le e$. Checking only the upper deviation on the right also
controls the lower deviation, by taking complements.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Proposition 6.11, p. 175, gives a one-bit obstruction; the exact finite criterion for all
capped sources is proved here. -/
theorem criterion [Nonempty Y] (f : X → Y) {K : ℕ} (hk : 0 < K) (hN : K ≤ Fintype.card X) (e : ℝ) :
    (∀ p, Capped K p → ∀ T, |event f p T - T.card / (Fintype.card Y : ℝ)| ≤ e) ↔
    ∀ T : Finset Y, (min (univ.filter (fun x ↦ f x ∈ T)).card K : ℕ) / (K:ℝ) -
      T.card / (Fintype.card Y : ℝ) ≤ e := by
  classical
  constructor
  · intro H T; obtain ⟨A,_,hA,he⟩ := (event_capacity f T hk hN).2
    have h := (abs_le.mp (H _ hA T)).2; rwa [he] at h
  · intro H p hp T
    have ub (S : Finset Y) : event f p S - S.card / (Fintype.card Y : ℝ) ≤ e :=
      (sub_le_sub_right ((event_capacity f S hk hN).1 p hp) _).trans (H S)
    have total : event f p T + event f p Tᶜ = 1 := by
      rw [event,event,← hp.2,
        ← sum_filter_add_sum_filter_not (s := univ) (p := fun x ↦ f x ∈ T)]; simp
    have hm : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have sz : (Tᶜ.card:ℝ) / Fintype.card Y = 1 - T.card / Fintype.card Y := by
      rw [card_compl,Nat.cast_sub (card_le_univ T), sub_div,div_self hm]
    have h := ub Tᶜ; rw [sz] at h; exact abs_le.mpr ⟨by linarith,ub T⟩


private lemma large_union (f : X → Y) {q h : ℕ} (hq : Fintype.card X = q * Fintype.card Y)
    (hh : 1 ≤ h) (hM : h ≤ Fintype.card Y) :
    ∃ T : Finset Y, T.card = h ∧ q*h ≤ (univ.filter (fun x ↦ f x ∈ T)).card := by
  classical
  let M := Fintype.card Y
  let C := (univ : Finset Y).powersetCard h
  have cnt (y : Y) : (C.filter (fun T ↦ y ∈ T)).card = (M-1).choose (h-1) := by
    simpa [C,M] using card_filter_powersetCard_subset ({y}:Finset Y) univ h (subset_univ _)
      (by simpa using hh)
  have sum : (∑ T ∈ C, (univ.filter (fun x ↦ f x ∈ T)).card) =
      Fintype.card X * (M-1).choose (h-1) := by
    simp_rw [card_filter]; rw [sum_comm]
    have H (x : X) : (∑ T ∈ C, if f x ∈ T then 1 else 0) = (M-1).choose (h-1) := by
      rw [← card_filter]; exact cnt _
    simp_rw [H]; simp
  have H : M * (M-1).choose (h-1) = M.choose h * h := by
    have := Nat.add_one_mul_choose_eq (M-1) (h-1)
    rwa [Nat.sub_add_cancel (show 1 ≤ M from hh.trans hM), Nat.sub_add_cancel hh] at this
  obtain ⟨T,hT,hmax⟩ := exists_max_image C (fun T ↦ (univ.filter (fun x ↦ f x ∈ T)).card)
    (powersetCard_nonempty.mpr (by simpa using hM))
  refine ⟨T,(mem_powersetCard.mp hT).2,?_⟩
  have av := sum_le_sum (s := C) hmax
  rw [sum,hq] at av
  change (q*M)*(M-1).choose (h-1) ≤ _ at av
  rw [Nat.mul_assoc, H] at av
  have nc : C.card = M.choose h := by simp [C,M]
  rw [sum_const,nsmul_eq_mul,nc] at av
  exact Nat.le_of_mul_le_mul_left
    (le_trans (by ac_rfl : M.choose h * (q*h) = q*(M.choose h*h)).le av)
    (Nat.choose_pos hM)

/-- **Exact aligned minimax error of seedless extraction.** For finite input and nonempty
finite output alphabets with $|X|=q|Y|$, let $q>0$, $1\le h\le |Y|$, and cap each input
atom by $1/(qh)$. Every deterministic map has a capped source concentrated on an event
of $h$ output symbols, so its error from uniform is at least $1-h/|Y|$. If every output
has exactly $q$ preimages, no capped source has larger error on any event. Thus equal-size
fibers are optimal at these caps; the extremizing source may depend on the map.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Proposition 6.11, p. 175, treats one output bit and an $(n-1)$-source. The general
minimax bound and balanced-fiber upper bound are proved here. -/
theorem aligned_minimax [Nonempty Y] (f : X → Y) {q h : ℕ} (hq : 0 < q) (hh : 0 < h)
    (hM : h ≤ Fintype.card Y) (hX : Fintype.card X = q * Fintype.card Y) :
    (∃ p, Capped (q*h) p ∧ ∃ T : Finset Y, T.card = h ∧ event f p T = 1) ∧
    ((∀ y, (univ.filter fun x ↦ f x = y).card = q) → ∀ p, Capped (q*h) p → ∀ T,
      |event f p T - T.card / (Fintype.card Y : ℝ)| ≤ 1 - h / Fintype.card Y) := by
  classical
  have hp := Nat.mul_pos hq hh
  have hN : q*h ≤ Fintype.card X := hX ▸ Nat.mul_le_mul_left _ hM
  have posM : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have posh : (0:ℝ) < h := by exact_mod_cast hh
  have posq : (0:ℝ) < q := by exact_mod_cast hq
  constructor
  · obtain ⟨T,sz,pre⟩ := large_union f hX hh hM
    obtain ⟨A,_,hA,hm⟩ := (event_capacity f T hp hN).2
    have hne : ((q*h : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    exact ⟨_, hA, T, sz, by simpa only [min_eq_right pre, div_self hne] using hm⟩
  · intro hbal
    apply (criterion f hp hN _).mpr; intro T
    have hc := sum_card_fiberwise_eq_card_filter (univ : Finset X) T f
    simp_rw [hbal] at hc
    rw [sum_const,nsmul_eq_mul] at hc
    rw [← hc]; have hpos : h ≤ Fintype.card Y := hM
    by_cases hT : T.card ≤ h
    · rw [min_eq_left (by simpa [Nat.mul_comm q] using Nat.mul_le_mul_right q hT)]
      push_cast; have he : ((T.card:ℝ)*q)/(q*h) = T.card/h := by field_simp
      rw [he]; field_simp [posh.ne',posM.ne']
      have aa : (T.card:ℝ) ≤ h := by exact_mod_cast hT
      have bb : (h:ℝ) ≤ Fintype.card Y := by exact_mod_cast hM
      nlinarith [mul_nonneg (sub_nonneg.mpr aa) (sub_nonneg.mpr bb)]
    · rw [min_eq_right (by simpa [Nat.mul_comm q] using Nat.mul_le_mul_right q (le_of_not_ge hT))]
      simp only [Nat.cast_mul, div_self (mul_pos posq posh).ne', sub_le_sub_iff_left]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (le_of_not_ge hT)) posM.le


/-- **The product projection meets the minimax bound.** On labels consisting of a hidden
coordinate with $q>0$ values and an output in a nonempty finite set $Y$, discard the hidden
coordinate. For $1\le h\le |Y|$, all sources of cap $1/(qh)$ have event error at most
$1-h/|Y|$ under the projection. Every map on the same input and output sets, the projection
included, has a source of cap $1/(qh)$ with mass one on an event of $h$ output symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Proposition 6.11, p. 175, exhibits the binary impossibility at one bit of entropy loss;
the optimal finite projection is proved here. -/
theorem projection [Nonempty Y] {q h : ℕ} (hq : 0 < q) (hh : 0 < h) (hM : h ≤ Fintype.card Y) :
    (∀ f : Fin q × Y → Y, ∃ p, Capped (q*h) p ∧ ∃ T : Finset Y, T.card = h ∧ event f p T = 1) ∧
    (∀ p : Fin q × Y → ℝ, Capped (q*h) p → ∀ T : Finset Y,
      |event Prod.snd p T - T.card / (Fintype.card Y : ℝ)| ≤ 1 - h / Fintype.card Y) := by
  classical
  have sz : Fintype.card (Fin q × Y) = q * Fintype.card Y := by simp
  refine ⟨fun f ↦ (aligned_minimax f hq hh hM sz).1, (aligned_minimax Prod.snd hq hh hM sz).2 ?_⟩
  intro y
  have S : (univ.filter fun x : Fin q × Y ↦ x.2 = y) = (univ : Finset (Fin q)) ×ˢ {y} := by
    ext ⟨a,b⟩; simp [eq_comm]
  simp [S]

/-- **Every bit output can be forced by a flat half-size source.** Given $n+1$ input bits
and any deterministic Boolean map, some set of exactly $2^n$ inputs makes the map constant.
A uniform draw from that set has min-entropy $n$, while its extracted bit has no randomness.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.3, Proposition 6.11, p. 175, gives a constant extracted bit for an $(n-1)$-source of length
$n$. Here the witness is explicitly flat on half the inputs. -/
theorem forced_bit (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) :
    ∃ b : Bool, ∃ A : Finset (Fin (n + 1) → Bool), A.card = 2^n ∧ ∀ x ∈ A, f x = b := by
  classical
  obtain ⟨b,hb⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := f) (n := 2^n)
    (by simp [pow_succ,Nat.mul_comm])
  obtain ⟨A,hA,sz⟩ := exists_subset_card_eq hb
  exact ⟨b,A,sz,fun x hx ↦ (mem_filter.mp (hA hx)).2⟩

end InformationTheory.SeedlessFiberObstruction
