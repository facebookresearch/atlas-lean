/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Double-sided precaution and the shortage of warranty incentives -/

@[expose] public section
namespace MathlibExt.GameTheory.WarrantyCareShortfall

/-- **Expected private outlays for maker and user.** Failure costs $H$. Without care a
party's failure factor is one; with care the maker lowers its factor to $r$ at cost $m$,
and the user lowers its factor to $s$ at cost $b$. Failure probability is the product.
On failure a warranty reimburses $w$ of the user's loss. On success an outside reward
$z$ pays $t$ to the maker and the balance to the user. The pair records expected cost,
including direct care costs and subtracting rewards. A true action means care.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
payoffs. The precaution technology and warranty outlays are defined here. -/
def outlays (r s m b H z w t : ℝ) (i j : Bool) : ℝ × ℝ :=
  let p := (if i then r else 1) * (if j then s else 1)
  ((if i then m else 0) + p * w - (1 - p) * t,
    (if j then b else 0) + p * (H - w) - (1 - p) * (z - t))

/-- **The shortage of private stakes is exactly the minimum external success reward.**
Let $0<r,s<1$, let care costs $m,b$ be positive, and let $H≥0$. Define $M=m/((1-r)s)$
and $B=b/(r(1-s))$. At any legal split $0≤w≤H$, $0≤t≤z$, joint care is a Nash equilibrium
exactly when $M≤w+t≤H+z-B$. Thus the least outside success reward permitting joint care
is $\max(0,M+B-H)$. Incentives are weak at the boundary. For $r=s=1/2$, $m=b=3/4$
and $H=4$, joint care strictly minimizes expected physical damage plus effort cost over
all four profiles, but no warranty alone implements it; a success reward of two does.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, describes pure
equilibrium. The funding threshold and the efficient but unimplementable case are proved here. -/
theorem funding (r s m b H : ℝ) (rr : r ∈ Set.Ioo 0 1) (ss : s ∈ Set.Ioo 0 1)
    (mc : 0 < m) (bc : 0 < b) (damage : 0 ≤ H) :
    let both := fun r s m b H z w t => let U := outlays r s m b H z w t
      (∀ i, (U true true).1 ≤ (U i true).1) ∧ ∀ j, (U true true).2 ≤ (U true j).2
    let ok := fun r s m b H z => ∃ w ∈ Set.Icc 0 H,∃ t ∈ Set.Icc 0 z, both r s m b H z w t
    let M := m / ((1 - r) * s); let B := b / (r * (1 - s))
    let social := fun i j => let u := outlays (1 / 2) (1 / 2) (3 / 4) (3 / 4) 4 0 0 0 i j
      u.1 + u.2
    (∀ z w t, both r s m b H z w t ↔ w + t ∈ Set.Icc M (H + z - B)) ∧
      (∀ z, ok r s m b H z ↔ max 0 (M + B - H) ≤ z) ∧
      (∀ i j, social true true ≤ social i j ∧ (social true true=social i j ↔ i=true ∧ j=true)) ∧
      ¬ok (1 / 2) (1 / 2) (3 / 4) (3 / 4) 4 0 ∧ ok (1 / 2) (1 / 2) (3 / 4) (3 / 4) 4 2 := by
  intro both ok M B social
  have law (R S x y h z w t : ℝ) (ar : R ∈ Set.Ioo 0 1) (as' : S ∈ Set.Ioo 0 1) :
      both R S x y h z w t ↔ w + t ∈ Set.Icc (x / ((1 - R) * S)) (h + z - y / (R * (1 - S))) := by
    have l := mul_pos (sub_pos.mpr ar.2) as'.1; have u := mul_pos ar.1 (sub_pos.mpr as'.2)
    rw [Set.mem_Icc, div_le_iff₀ l,
      show w + t≤h + z - y / (R * (1 - S)) ↔ y / (R * (1 - S))≤h + z - (w + t) by
      constructor <;> intro e <;> linarith only [e], div_le_iff₀ u]
    constructor
    · rintro ⟨a, b'⟩; have e := a false; have f := b' false
      dsimp [outlays] at e f; exact ⟨by linarith only [e], by linarith only [f]⟩
    · rintro ⟨l', u'⟩; constructor <;> intro i <;> cases i <;>
        dsimp [outlays] <;> linarith only [l', u']
  have mp : 0<M := div_pos mc (mul_pos (sub_pos.mpr rr.2) ss.1)
  have bp : 0<B := div_pos bc (mul_pos rr.1 (sub_pos.mpr ss.2))
  refine ⟨fun z w t => law _ _ _ _ _ _ _ _ rr ss, ?_, ?_, ?_, ?_⟩
  · intro z; constructor
    · rintro ⟨w, _, t, ht, yes⟩; obtain ⟨l, u⟩ := (law _ _ _ _ _ _ _ _ rr ss).1 yes
      exact max_le (ht.1.trans ht.2) (by dsimp [M, B]; linarith only [l, u])
    · intro h; have zn := (le_max_left ..).trans h; have cap := (le_max_right ..).trans h
      let w := min H M; have wlo : 0 ≤ w := le_min damage mp.le; have wh : w ≤ H := min_le_left ..
      have wm : w ≤ M := min_le_right ..
      have rem : M - w ≤ z := by dsimp [w]; rcases le_total H M with e|e <;>
        simp only [min_eq_left, min_eq_right, *] <;> linarith only [cap, bp, zn]
      refine ⟨w,⟨wlo, wh⟩, M - w,⟨sub_nonneg.mpr wm, rem⟩, (law _ _ _ _ _ _ _ _ rr ss).2 ?_⟩
      change M≤w + (M - w) ∧ w + (M - w)≤H + z - B; constructor <;> linarith only [cap]
  · intro i j; cases i <;> cases j <;> norm_num [social, outlays]
  · rintro ⟨w, _, t, _, e⟩; have h := (law _ _ _ _ _ _ _ _ (by constructor <;> norm_num)
        (by constructor <;> norm_num)).1 e
    norm_num [Set.mem_Icc] at h
  · refine ⟨3, by norm_num, 0, by norm_num, ?_⟩
    constructor <;> intro i <;> cases i <;> norm_num [outlays]

end MathlibExt.GameTheory.WarrantyCareShortfall
