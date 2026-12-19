/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Private mixing of two bit rules across a source family

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.1.3, Definition 6.13, p. 176. Vadhan defines
statistical extraction error and seeded extraction. The private selector is sampled independently
and not revealed; the finite simultaneous bias certificate is not a strong extractor assertion.
-/

@[expose] public section
namespace MathlibExt.Probability.PrivateBitMixerObstructions
open Finset
variable {I : Type*} [Finite I]

/-- **Bias of a privately mixed output.** Choose the second of two candidate bit rules
with probability $t$ independently of the source. Their signed biases from one half combine
linearly, without requiring independent candidate outputs. The selector is not released.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.1.3, Definition 6.13, p. 176. Vadhan defines
statistical distance and seeded extraction. This private two-rule mixture is assessed only by its
marginal output law. -/
def bias (a b t : ℝ) := (1-t)*a+t*b

private theorem interval (c d : I → ℝ) (ε : ℝ) :
    (∃ t : ℝ,0 ≤ t ∧ t ≤ 1 ∧ ∀ i,c i+t*d i ≤ ε) ↔
      (∀ i,min (c i) (c i+d i) ≤ ε) ∧
      (∀ i j,d i<0 → 0<d j → c i*d j-c j*d i ≤ ε*(d j-d i)) := by
  classical
  let := Fintype.ofFinite I
  constructor
  · rintro ⟨t,ht,up,all⟩
    constructor
    · intro i; by_cases h : 0 ≤ d i
      · exact (min_le_left ..).trans ((le_add_of_nonneg_right (mul_nonneg ht h)).trans (all i))
      · apply (min_le_right ..).trans
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr up) (le_of_not_ge h)
        linarith [all i]
    · intro i j lo hi; have a := mul_le_mul_of_nonneg_right (all i) hi.le
      have b := mul_le_mul_of_nonneg_right (all j) (neg_nonneg.mpr lo.le); nlinarith
  · rintro ⟨ends,pair⟩
    let lows := (univ : Finset I).filter (fun i ↦ d i<0)
    let f := fun i ↦ (c i-ε)/(-d i)
    let bounds := insert (0:ℝ) (lows.image f)
    let nonempty : bounds.Nonempty := ⟨0,mem_insert_self ..⟩
    let t := bounds.max' nonempty
    have top (k : ℝ) (hk : 0 ≤ k) (h : ∀ i,d i<0 → f i ≤ k) : t ≤ k := by
      apply max'_le; intro v hv; rcases mem_insert.mp hv with rfl|hv; · exact hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv; exact h _ (mem_filter.mp hi).2
    have zero : 0 ≤ t := le_max' _ _ (mem_insert_self ..)
    refine ⟨t,zero,top 1 zero_le_one ?_,?_⟩
    · intro i lo; have e := ends i; rw [min_eq_right (by linarith)] at e
      apply (div_le_iff₀ (neg_pos.mpr lo)).mpr; linarith
    · intro j; rcases lt_trichotomy (d j) 0 with neg|z|pos
      · have seen : j ∈ lows := mem_filter.mpr ⟨mem_univ _,neg⟩
        have le : f j ≤ t := le_max' bounds (f j) (mem_insert_of_mem (mem_image_of_mem f seen))
        have hh := (div_le_iff₀ (neg_pos.mpr neg)).mp le; linarith
      · have e := ends j; simpa [z] using e
      · have cj := ends j; rw [min_eq_left (by linarith)] at cj
        have le : t ≤ (ε-c j)/d j := top _ (div_nonneg (sub_nonneg.mpr cj) pos.le) (by
          intro i neg; apply (div_le_div_iff₀ (neg_pos.mpr neg) pos).mpr
          nlinarith [pair i j neg pos])
        linarith [(le_div_iff₀ pos).mp le]

/-- **One or two signed source constraints suffice to reject calibration.** For a
finite family of sources with two known signed output biases per source, a common private
mixing probability keeps every absolute bias below or equal to the supplied tolerance iff
two finite tests pass. Each signed affine bias must be tolerable at some endpoint, and
each decreasing signed bias must have a lower requirement compatible with every increasing
one's upper requirement. These latter comparisons are cross-multiplied, so zero slopes
need no division. The signs of the two tested constraints may refer to the same source.
For bit probabilities these absolute biases are their distances from a fair bit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.1.3, Definition 6.13, p. 176. The book defines
extraction against a source class. The simultaneous affine feasibility certificate concerns two
fixed rules and one unrevealed selector, with no independence required between rules. -/
theorem calibrate (a b : I → ℝ) (ε : ℝ) :
    let sign := fun (h : Bool) (v : ℝ) ↦ if h then v else -v
    let c := fun u : I × Bool ↦ sign u.2 (a u.1)
    let d := fun u : I × Bool ↦ sign u.2 (b u.1)-c u
    (∃ t : ℝ,0 ≤ t ∧ t ≤ 1 ∧ ∀ i,|bias (a i) (b i) t| ≤ ε) ↔
      (∀ u,min (c u) (c u+d u) ≤ ε) ∧
        ∀ u v,d u<0 → 0<d v → c u*d v-c v*d u ≤ ε*(d v-d u) := by
  intro sign c d; rw [← interval c d ε]; apply exists_congr; intro t
  apply and_congr_right; intro _; apply and_congr_right; intro _; constructor
  · intro h u; obtain ⟨i,s⟩ := u; obtain ⟨lo,hi⟩ := abs_le.mp (h i)
    cases s <;> dsimp [c,d,sign,bias] at * <;> linarith
  · intro h i; have l := h (i,false); have r := h (i,true); dsimp [c,d,sign] at l r
    rw [abs_le]; dsimp [bias]; constructor <;> linarith

end MathlibExt.Probability.PrivateBitMixerObstructions
