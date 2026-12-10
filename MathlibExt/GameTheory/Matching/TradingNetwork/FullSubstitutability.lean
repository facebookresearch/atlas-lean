/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TradingNetwork.TransferableUtility
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Full substitutability in trading networks

An agent's preferences in a trading network are fully substitutable when, where its choices or
demands are single-valued, new opportunities to buy make it reject the purchases it rejected and
keep the sales it chose, and symmetrically for new opportunities to sell. This module states the
condition in four languages: choices of contracts (`IsChoiceFullySubstitutable`), demands at
prices (`IsDemandFullySubstitutable`), indicators of demands (`IsIndicatorFullySubstitutable`) and
the submodularity of the indirect utility (`IsSubmodularIndirectUtility`). It proves that the
choice and indicator languages imply the demand language
(`isDemandFullySubstitutable_of_choice_or_indicator`).

## Main definitions

* `IsChoiceFullySubstitutable`: choice-language full substitutability.

## Main results

* `isDemandFullySubstitutable_of_choice_or_indicator`: the choice and indicator languages imply
  the demand language.

## Implementation notes

* The choice language quantifies over all sets of contracts `Y, Z : Set (Ω × ℝ)`, as the source
  does; choices from them depend only on the agent's own contracts.
* From the choice language: the contracts available to `i` at prices `p`, inputs at prices of at
  least `p` and outputs at prices of at most `p`, give `i` nothing over `p`, so its choices from
  them are the outcomes of its demands at `p`. The demand language at `p` and `p'` is the choice
  language for these two sets.
* From the indicator language, whose price vectors are ordered on every trade: `i`'s demand
  depends only on the prices of its own trades, so the prices of the other trades are first set to
  those of the other vector.

Public helpers: `inputs`, `outputs`, `IsDemandFullySubstitutable`, `indicator`,
`IsIndicatorFullySubstitutable`, `indirectUtility`, `IsSubmodularIndirectUtility`,
`isDemandFullySubstitutable_of_isChoiceFullySubstitutable` and
`isDemandFullySubstitutable_of_isIndicatorFullySubstitutable`.

## References

* J. W. Hatfield, S. D. Kominers, A. Nichifor, M. Ostrovsky and A. Westkamp, *Full
  substitutability*, Theoretical Economics 14 (2019), 1535–1590,
  Sections 3 and 6.1, and Appendix A.
* J. W. Hatfield, S. D. Kominers, A. Nichifor, M. Ostrovsky and A. Westkamp, *Stability and
  Competitive Equilibrium in Trading Networks*, Journal of Political Economy 121(5) (2013),
  966–1005, Section II.A.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.TradingNetwork

namespace TUTradingNetwork

open Finset

variable {I Ω : Type*} [DecidableEq I] (N : TUTradingNetwork I Ω)

-- The contracts `Y_{→i}` of `Y` in which `i` is the buyer, its input contracts.
def inputs (i : I) (Y : Set (Ω × ℝ)) : Set (Ω × ℝ) := {y ∈ Y | N.buyer y.1 = i}

-- The contracts `Y_{i→}` of `Y` in which `i` is the seller, its output contracts.
def outputs (i : I) (Y : Set (Ω × ℝ)) : Set (Ω × ℝ) := {y ∈ Y | N.seller y.1 = i}

variable [DecidableEq Ω]

/-- **Full substitutability in trading networks.** Fix an agent `i` of a trading network, with
inputs `Ω_{→i}`, the trades it buys, and outputs `Ω_{i→}`, those it sells. Its preferences are
choice-language fully substitutable if, whenever `Cᵢ(Y) = {Y*}` and `Cᵢ(Z) = {Z*}`:
* if `Y_{i→} = Z_{i→}` and `Y_{→i} ⊆ Z_{→i}`, then `Y_{→i} \ Y* ⊆ Z_{→i} \ Z*` and
  `Y*_{i→} ⊆ Z*_{i→}`;
* symmetrically with inputs and outputs exchanged.

Beside it, in the same terms, and whenever `Dᵢ(p) = {Ψ}` and `Dᵢ(p') = {Ψ'}`:
* the preferences are demand-language fully substitutable if, when `p` and `p'` agree on `Ω_{i→}`
  and `p ≥ p'` on `Ω_{→i}`, every input of `Ψ'` whose price is the same at `p` and `p'` is in `Ψ`,
  and `Ψ_{i→} ⊆ Ψ'_{i→}`; and if, when they agree on `Ω_{→i}` and `p ≤ p'` on `Ω_{i→}`, every
  output of `Ψ'` whose price is the same at `p` and `p'` is in `Ψ`, and `Ψ_{→i} ⊆ Ψ'_{→i}`
  (`IsDemandFullySubstitutable`);
* they are indicator-language fully substitutable if, when `p ≤ p'`, `e_ω(Ψ) ≤ e_ω(Ψ')` for every
  trade `ω` of `i` with `p_ω = p'_ω`, where `e(Ψ)` is `1` on `Ψ_{→i}`, `-1` on `Ψ_{i→}` and `0`
  elsewhere (`indicator`, `IsIndicatorFullySubstitutable`);
* the indirect utility `Vᵢ(p) = max_{Ψ ⊆ Ωᵢ} Uᵢ([Ψ; p])` (`indirectUtility`) is submodular if
  `Vᵢ(p ⊓ p') + Vᵢ(p ⊔ p') ≤ Vᵢ(p) + Vᵢ(p')` for all `p` and `p'`
  (`IsSubmodularIndirectUtility`).

Source: J. W. Hatfield, S. D. Kominers, A. Nichifor, M. Ostrovsky and A. Westkamp, *Full
substitutability*, Theoretical Economics 14 (2019), 1535–1590, Sections 3.1–3.3, Definitions 1–3,
pp. 1542–1543, and Section 6.1, Definition 4, p. 1553 (the published version, read); the choice
language is also Definition 1 of their *Stability and Competitive Equilibrium in Trading Networks*,
Journal of Political Economy 121(5) (2013), 966–1005, Section II.A, p. 974 (the published version,
read). -/
def IsChoiceFullySubstitutable (i : I) : Prop :=
  (∀ (Y Z : Set (Ω × ℝ)) (Ys Zs : Finset (Ω × ℝ)), N.choice i Y = {Ys} → N.choice i Z = {Zs} →
      N.outputs i Y = N.outputs i Z → N.inputs i Y ⊆ N.inputs i Z →
      N.inputs i Y \ ↑Ys ⊆ N.inputs i Z \ ↑Zs ∧ N.outputs i ↑Ys ⊆ N.outputs i ↑Zs) ∧
  ∀ (Y Z : Set (Ω × ℝ)) (Ys Zs : Finset (Ω × ℝ)), N.choice i Y = {Ys} → N.choice i Z = {Zs} →
      N.inputs i Y = N.inputs i Z → N.outputs i Y ⊆ N.outputs i Z →
      N.outputs i Y \ ↑Ys ⊆ N.outputs i Z \ ↑Zs ∧ N.inputs i ↑Ys ⊆ N.inputs i ↑Zs

variable [Fintype Ω]

-- Demand-language full substitutability: when `i`'s demand is single-valued, lowering some input
-- prices keeps every input whose price did not fall and all outputs, and raising some output
-- prices keeps every output whose price did not rise and all inputs.
def IsDemandFullySubstitutable (i : I) : Prop :=
  (∀ (p p' : Ω → ℝ) (Ψ Ψ' : Finset Ω), N.demand i p = {Ψ} → N.demand i p' = {Ψ'} →
      (∀ ω, N.seller ω = i → p ω = p' ω) → (∀ ω, N.buyer ω = i → p' ω ≤ p ω) →
      (∀ ω ∈ Ψ', N.buyer ω = i → p ω = p' ω → ω ∈ Ψ) ∧ ∀ ω ∈ Ψ, N.seller ω = i → ω ∈ Ψ') ∧
  ∀ (p p' : Ω → ℝ) (Ψ Ψ' : Finset Ω), N.demand i p = {Ψ} → N.demand i p' = {Ψ'} →
      (∀ ω, N.buyer ω = i → p ω = p' ω) → (∀ ω, N.seller ω = i → p ω ≤ p' ω) →
      (∀ ω ∈ Ψ', N.seller ω = i → p ω = p' ω → ω ∈ Ψ) ∧ ∀ ω ∈ Ψ, N.buyer ω = i → ω ∈ Ψ'

-- The indicator `e(Ψ)` of a set of trades: `1` on its inputs, `-1` on its outputs, `0` elsewhere.
def indicator (i : I) (Ψ : Finset Ω) (ω : Ω) : ℤ :=
  if ω ∈ Ψ ∧ N.buyer ω = i then 1 else if ω ∈ Ψ ∧ N.seller ω = i then -1 else 0

-- Indicator-language full substitutability: when `i`'s demand is single-valued at `p ≤ p'`, the
-- indicator of its demand does not decrease on the trades of `i` whose price did not change.
def IsIndicatorFullySubstitutable (i : I) : Prop :=
  ∀ (p p' : Ω → ℝ) (Ψ Ψ' : Finset Ω), N.demand i p = {Ψ} → N.demand i p' = {Ψ'} → p ≤ p' →
    ∀ ω, N.Involves i ω → p ω = p' ω → N.indicator i Ψ ω ≤ N.indicator i Ψ' ω

-- The indirect utility `Vᵢ(p) = max_{Ψ ⊆ Ωᵢ} Uᵢ([Ψ; p])`.
noncomputable def indirectUtility (i : I) (p : Ω → ℝ) : WithBot ℝ :=
  (N.tradesOf i).powerset.sup' ⟨∅, empty_mem_powerset _⟩ fun Ψ => N.utility i (outcomeOf Ψ p)

-- The indirect utility is submodular: `Vᵢ(p ⊓ p') + Vᵢ(p ⊔ p') ≤ Vᵢ(p) + Vᵢ(p')`.
def IsSubmodularIndirectUtility (i : I) : Prop :=
  ∀ p p' : Ω → ℝ, N.indirectUtility i (p ⊓ p') + N.indirectUtility i (p ⊔ p') ≤
    N.indirectUtility i p + N.indirectUtility i p'

/-! ### Choices from the contracts available at given prices -/

variable {N}

-- The contracts `Xᵢ(p)` available to `i` at the prices `p`: inputs at prices of at least `p`, and
-- outputs at prices of at most `p`.
private def available (N : TUTradingNetwork I Ω) (i : I) (p : Ω → ℝ) : Set (Ω × ℝ) :=
  {x | (N.buyer x.1 = i ∧ p x.1 ≤ x.2) ∨ (N.seller x.1 = i ∧ x.2 ≤ p x.1)}

omit [DecidableEq Ω] [Fintype Ω] in
private theorem mem_available_of_buyer {i : I} {p : Ω → ℝ} {x : Ω × ℝ} (h : N.buyer x.1 = i) :
    x ∈ available N i p ↔ p x.1 ≤ x.2 := by
  have : N.seller x.1 ≠ i := fun hs => N.seller_ne_buyer x.1 (hs.trans h.symm)
  simp only [available, Set.mem_ofPred_eq, h, this, true_and, false_and, or_false]

omit [DecidableEq Ω] [Fintype Ω] in
private theorem mem_available_of_seller {i : I} {p : Ω → ℝ} {x : Ω × ℝ} (h : N.seller x.1 = i) :
    x ∈ available N i p ↔ x.2 ≤ p x.1 := by
  have : N.buyer x.1 ≠ i := fun hb => N.seller_ne_buyer x.1 (h.trans hb.symm)
  simp only [available, Set.mem_ofPred_eq, h, this, true_and, false_and, false_or]

private theorem isCandidate_outcomeOf {i : I} {p : Ω → ℝ} {Φ : Finset Ω} (hΦ : Φ ⊆ N.tradesOf i) :
    N.IsCandidate i (available N i p) (outcomeOf Φ p) := by
  have hinv : ∀ z ∈ outcomeOf Φ p, N.Involves i z.1 := fun z hz =>
    (mem_filter.1 (hΦ (mem_outcomeOf.1 hz).1)).2
  refine ⟨⟨fun z hz => ?_, hinv⟩, isFeasible_outcomeOf Φ p⟩
  have hz' := mem_outcomeOf.1 (mem_coe.1 hz)
  rcases hinv z (mem_coe.1 hz) with h | h
  · exact (mem_available_of_seller h).2 hz'.2.le
  · exact (mem_available_of_buyer h).2 hz'.2.ge

omit [Fintype Ω] in
-- On contracts available at `p`, each agent gains nothing over the prices `p`, and gains exactly
-- nothing only on contracts at the prices `p`.
private theorem priceGain_nonpos {i : I} {p : Ω → ℝ} {W : Finset (Ω × ℝ)}
    (hW : N.IsCandidate i (available N i p) W) :
    N.priceGain i W p ≤ 0 ∧ (N.priceGain i W p = 0 → W = outcomeOf (W.image Prod.fst) p) := by
  have hterm : ∀ w ∈ W, ((if N.seller w.1 = i then w.2 - p w.1 else 0) -
      (if N.buyer w.1 = i then w.2 - p w.1 else 0)) ≤ 0 ∧
      (((if N.seller w.1 = i then w.2 - p w.1 else 0) -
        (if N.buyer w.1 = i then w.2 - p w.1 else 0)) = 0 → w.2 = p w.1) := fun w hw => by
    have hav := hW.1.1 (mem_coe.2 hw)
    rcases hW.1.2 w hw with h | h
    · have hb : N.buyer w.1 ≠ i := fun hb => N.seller_ne_buyer w.1 (h.trans hb.symm)
      have := (mem_available_of_seller h).1 hav
      simp only [h, hb, ↓reduceIte, sub_zero]
      exact ⟨by linarith, fun h0 => by linarith⟩
    · have hs : N.seller w.1 ≠ i := fun hs => N.seller_ne_buyer w.1 (hs.trans h.symm)
      have := (mem_available_of_buyer h).1 hav
      simp only [h, hs, ↓reduceIte, zero_sub, neg_nonpos, neg_eq_zero]
      exact ⟨by linarith, fun h0 => by linarith⟩
  have hle : N.priceGain i W p ≤ 0 := sum_nonpos fun w hw => (hterm w hw).1
  refine ⟨hle, fun h0 => ?_⟩
  have hzero := (sum_eq_zero_iff_of_nonpos fun w hw => (hterm w hw).1).1 h0
  ext z
  rw [mem_outcomeOf, mem_image]
  constructor
  · exact fun hz => ⟨⟨z, hz, rfl⟩, (hterm z hz).2 (hzero z hz)⟩
  · rintro ⟨⟨w, hw, hwz⟩, hz⟩
    have : w = z := Prod.ext hwz (by rw [(hterm w hw).2 (hzero w hw), hz, hwz])
    exact this ▸ hw

omit [Fintype Ω] in
private theorem utility_le_outcomeOf {i : I} {p : Ω → ℝ} {W : Finset (Ω × ℝ)}
    (hW : N.IsCandidate i (available N i p) W) :
    N.utility i W ≤ N.utility i (outcomeOf (W.image Prod.fst) p) := by
  rw [utility_eq_add_priceGain hW.2 i p]
  calc _ ≤ N.utility i (outcomeOf (W.image Prod.fst) p) + ((0 : ℝ) : WithBot ℝ) :=
        add_le_add le_rfl (WithBot.coe_le_coe.2 (priceGain_nonpos hW).1)
    _ = _ := by rw [WithBot.coe_zero, add_zero]

private theorem image_fst_subset_tradesOf {i : I} {Y : Set (Ω × ℝ)} {W : Finset (Ω × ℝ)}
    (hW : N.IsCandidate i Y W) : W.image Prod.fst ⊆ N.tradesOf i := fun ω hω => by
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hω
  exact mem_filter.2 ⟨mem_univ _, hW.1.2 w hw⟩

-- The choices from the contracts available at `p` are the outcomes of the demands at `p`.
private theorem choice_available (i : I) (p : Ω → ℝ) :
    N.choice i (available N i p) = (fun Ψ => outcomeOf Ψ p) '' N.demand i p := by
  ext Z
  constructor
  · intro hZ
    have hdem : Z.image Prod.fst ∈ N.demand i p :=
      ⟨image_fst_subset_tradesOf hZ.1, fun Φ hΦ =>
        (hZ.2 _ (isCandidate_outcomeOf hΦ)).trans (utility_le_outcomeOf hZ.1)⟩
    refine ⟨Z.image Prod.fst, hdem, ?_⟩
    -- `Z` gains nothing over the prices `p`, so its contracts are at the prices `p`.
    have hge := hZ.2 _ (isCandidate_outcomeOf (p := p) (image_fst_subset_tradesOf hZ.1))
    have hne := ne_bot_of_mem_demand hdem
    rw [utility_eq_add_priceGain hZ.1.2 i p] at hge
    obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.1 hne
    rw [← hx, ← WithBot.coe_add, WithBot.coe_le_coe] at hge
    exact ((priceGain_nonpos hZ.1).2 (le_antisymm (priceGain_nonpos hZ.1).1 (by linarith))).symm
  · rintro ⟨Ψ, hΨ, rfl⟩
    exact ⟨isCandidate_outcomeOf hΨ.1, fun W hW => (utility_le_outcomeOf hW).trans
      (hΨ.2 _ (image_fst_subset_tradesOf hW))⟩

private theorem choice_available_eq {i : I} {p : Ω → ℝ} {Ψ : Finset Ω} (h : N.demand i p = {Ψ}) :
    N.choice i (available N i p) = {outcomeOf Ψ p} := by
  rw [choice_available, h, Set.image_singleton]

/-! ### Choice language implies demand language -/

-- Choice-language full substitutability implies demand-language full substitutability.
theorem isDemandFullySubstitutable_of_isChoiceFullySubstitutable {i : I}
    (h : N.IsChoiceFullySubstitutable i) : N.IsDemandFullySubstitutable i := by
  refine ⟨fun p p' Ψ Ψ' hp hp' hout hin => ?_, fun p p' Ψ Ψ' hp hp' hin hout => ?_⟩
  · obtain ⟨h1, h2⟩ := h.1 (available N i p) (available N i p') _ _ (choice_available_eq hp)
      (choice_available_eq hp') (by
        ext x
        simp only [outputs, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hx, hs⟩ => ⟨(mem_available_of_seller hs).2
          ((hout x.1 hs) ▸ (mem_available_of_seller hs).1 hx), hs⟩,
          fun ⟨hx, hs⟩ => ⟨(mem_available_of_seller hs).2
          ((hout x.1 hs).symm ▸ (mem_available_of_seller hs).1 hx), hs⟩⟩) (by
        rintro x ⟨hx, hb⟩
        exact ⟨(mem_available_of_buyer hb).2
          ((hin x.1 hb).trans ((mem_available_of_buyer hb).1 hx)), hb⟩)
    refine ⟨fun ω hω hb hpω => ?_, fun ω hω hs => ?_⟩
    · by_contra hnot
      have hmem : (ω, p ω) ∈ inputs N i (available N i p) \ ↑(outcomeOf Ψ p) :=
        ⟨⟨(mem_available_of_buyer hb).2 le_rfl, hb⟩, fun hc => hnot (mem_outcomeOf.1 hc).1⟩
      exact (h1 hmem).2 (mem_outcomeOf.2 ⟨hω, hpω⟩)
    · have hmem : (ω, p ω) ∈ outputs N i (↑(outcomeOf Ψ p) : Set (Ω × ℝ)) :=
        ⟨mem_outcomeOf.2 ⟨hω, rfl⟩, hs⟩
      exact (mem_outcomeOf.1 (h2 hmem).1).1
  · obtain ⟨h1, h2⟩ := h.2 (available N i p) (available N i p') _ _ (choice_available_eq hp)
      (choice_available_eq hp') (by
        ext x
        simp only [inputs, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hx, hb⟩ => ⟨(mem_available_of_buyer hb).2
          ((hin x.1 hb) ▸ (mem_available_of_buyer hb).1 hx), hb⟩,
          fun ⟨hx, hb⟩ => ⟨(mem_available_of_buyer hb).2
          ((hin x.1 hb).symm ▸ (mem_available_of_buyer hb).1 hx), hb⟩⟩) (by
        rintro x ⟨hx, hs⟩
        exact ⟨(mem_available_of_seller hs).2 (((mem_available_of_seller hs).1 hx).trans
          (hout x.1 hs)), hs⟩)
    refine ⟨fun ω hω hs hpω => ?_, fun ω hω hb => ?_⟩
    · by_contra hnot
      have hmem : (ω, p ω) ∈ outputs N i (available N i p) \ ↑(outcomeOf Ψ p) :=
        ⟨⟨(mem_available_of_seller hs).2 le_rfl, hs⟩, fun hc => hnot (mem_outcomeOf.1 hc).1⟩
      exact (h1 hmem).2 (mem_outcomeOf.2 ⟨hω, hpω⟩)
    · have hmem : (ω, p ω) ∈ inputs N i (↑(outcomeOf Ψ p) : Set (Ω × ℝ)) :=
        ⟨mem_outcomeOf.2 ⟨hω, rfl⟩, hb⟩
      exact (mem_outcomeOf.1 (h2 hmem).1).1

/-! ### Indicator language implies demand language -/

omit [Fintype Ω] in
private theorem indicator_le_one (i : I) (Ψ : Finset Ω) (ω : Ω) : N.indicator i Ψ ω ≤ 1 := by
  unfold indicator
  split_ifs <;> norm_num

omit [Fintype Ω] in
private theorem neg_one_le_indicator (i : I) (Ψ : Finset Ω) (ω : Ω) : -1 ≤ N.indicator i Ψ ω := by
  unfold indicator
  split_ifs <;> norm_num

omit [Fintype Ω] in
private theorem indicator_eq_one {i : I} {Ψ : Finset Ω} {ω : Ω} :
    N.indicator i Ψ ω = 1 ↔ ω ∈ Ψ ∧ N.buyer ω = i := by
  unfold indicator
  split_ifs with h1 h2 <;> simp_all

omit [Fintype Ω] in
private theorem indicator_eq_neg_one {i : I} {Ψ : Finset Ω} {ω : Ω} :
    N.indicator i Ψ ω = -1 ↔ ω ∈ Ψ ∧ N.seller ω = i := by
  unfold indicator
  split_ifs with h1 h2
  · simp only [false_iff, not_and]
    exact fun _ hs => N.seller_ne_buyer ω (hs.trans h1.2.symm)
  · simp only [h2, and_self]
  · simp only [false_iff]
    exact h2

private theorem demand_congr {i : I} {p q : Ω → ℝ} (h : ∀ ω, N.Involves i ω → p ω = q ω) :
    N.demand i p = N.demand i q := by
  have key : ∀ Φ ⊆ N.tradesOf i, outcomeOf Φ p = outcomeOf Φ q := fun Φ hΦ =>
    image_congr fun ω hω => by rw [h ω (mem_filter.1 (hΦ hω)).2]
  ext Ψ
  exact and_congr_right fun hΨ => forall₂_congr fun Φ hΦ => by rw [key Φ hΦ, key Ψ hΨ]

-- Indicator-language full substitutability implies demand-language full substitutability.
theorem isDemandFullySubstitutable_of_isIndicatorFullySubstitutable {i : I}
    (h : N.IsIndicatorFullySubstitutable i) : N.IsDemandFullySubstitutable i := by
  refine ⟨fun p p' Ψ Ψ' hp hp' hout hin => ?_, fun p p' Ψ Ψ' hp hp' hin hout => ?_⟩
  · -- compare `p` with the prices `q`, equal to `p'` on the trades of `i` and to `p` elsewhere
    set q : Ω → ℝ := fun ω => if N.Involves i ω then p' ω else p ω
    have hq : N.demand i q = {Ψ'} := by
      rw [← hp']
      exact demand_congr fun ω hω => by simp only [q, hω, ↓reduceIte]
    have hqp : q ≤ p := fun ω => by
      simp only [q]
      split_ifs with hω
      · rcases hω with hs | hb
        · exact (hout ω hs).ge
        · exact hin ω hb
      · exact le_rfl
    have key := h q p Ψ' Ψ hq hp hqp
    refine ⟨fun ω hω hb hpω => ?_, fun ω hω hs => ?_⟩
    · have := key ω (Or.inr hb) (by
        have hv : N.Involves i ω := Or.inr hb
        simp only [q, hv, ↓reduceIte, hpω])
      rw [indicator_eq_one.2 ⟨hω, hb⟩] at this
      exact (indicator_eq_one.1 (le_antisymm (indicator_le_one _ _ _) this)).1
    · have := key ω (Or.inl hs) (by
        have hv : N.Involves i ω := Or.inl hs
        simp only [q, hv, ↓reduceIte, hout ω hs])
      rw [indicator_eq_neg_one.2 ⟨hω, hs⟩] at this
      exact (indicator_eq_neg_one.1 (le_antisymm this (neg_one_le_indicator _ _ _))).1
  · -- compare `p'` with the prices `q`, equal to `p` on the trades of `i` and to `p'` elsewhere
    set q : Ω → ℝ := fun ω => if N.Involves i ω then p ω else p' ω
    have hq : N.demand i q = {Ψ} := by
      rw [← hp]
      exact demand_congr fun ω hω => by simp only [q, hω, ↓reduceIte]
    have hqp : q ≤ p' := fun ω => by
      simp only [q]
      split_ifs with hω
      · rcases hω with hs | hb
        · exact hout ω hs
        · exact (hin ω hb).le
      · exact le_rfl
    have key := h q p' Ψ Ψ' hq hp' hqp
    refine ⟨fun ω hω hs hpω => ?_, fun ω hω hb => ?_⟩
    · have := key ω (Or.inl hs) (by
        have hv : N.Involves i ω := Or.inl hs
        simp only [q, hv, ↓reduceIte, hpω])
      rw [indicator_eq_neg_one.2 ⟨hω, hs⟩] at this
      exact (indicator_eq_neg_one.1 (le_antisymm this (neg_one_le_indicator _ _ _))).1
    · have := key ω (Or.inr hb) (by
        have hv : N.Involves i ω := Or.inr hb
        simp only [q, hv, ↓reduceIte, hin ω hb])
      rw [indicator_eq_one.2 ⟨hω, hb⟩] at this
      exact (indicator_eq_one.1 (le_antisymm (indicator_le_one _ _ _) this)).1

/-- **Choice-language full substitutability implies demand-language full substitutability.** In a
trading network, if an agent's preferences are choice-language fully substitutable, they are
demand-language fully substitutable. Indicator-language full substitutability also implies
demand-language full substitutability.

Source's version: Hatfield et al. prove the three languages equivalent (Theorem 1, through
Theorem A.1, whose proof includes these two implications as Lemmas 4 and 7).

Source: J. W. Hatfield, S. D. Kominers, A. Nichifor, M. Ostrovsky and A. Westkamp, *Full
substitutability*, Theoretical Economics 14 (2019), 1535–1590, Section 3.4, Theorem 1,
p. 1544, and Appendix A, Lemmas 4 and 7, pp. 1569 and 1571 (the published version, read). -/
theorem isDemandFullySubstitutable_of_choice_or_indicator (i : I) :
    (N.IsChoiceFullySubstitutable i → N.IsDemandFullySubstitutable i) ∧
      (N.IsIndicatorFullySubstitutable i → N.IsDemandFullySubstitutable i) :=
  ⟨isDemandFullySubstitutable_of_isChoiceFullySubstitutable,
    isDemandFullySubstitutable_of_isIndicatorFullySubstitutable⟩

end TUTradingNetwork

end MathlibExt.GameTheory.Matching.TradingNetwork
