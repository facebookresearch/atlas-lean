/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # A strict mixed-menu premium with a balanced buyer and two specialists -/

@[expose] public section
namespace MathlibExt.GameTheory.StrictMixedBundling

/-- **Strict demand for a two-item posted menu.** The customer's additive values are
$x,y$. The four options in order are no purchase, the first good, the second good, and
both. Their prices are $0,p,q,r$. Strict demand means that the declared option gives
strictly higher surplus than every other option, including no purchase if it buys.
The seller can serve all customers; there is no competition for a single inventory unit.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 16.2, p. 297, uses two additive
goods. The anonymous menu with strict choices is defined here. -/
def wants (x y p q r : ℝ) (i : Fin 4) :=
  let U : Fin 4 → ℝ := ![0, x - p, y - q, x + y - r]
  ∀ j, j≠i → U j<U i

/-- **The strict mixed menu has an unattained, sharply bounded revenue advantage.**
Three customers value the two goods at $(H,0),(0,H),(l,l)$, where $0<l<H<2l$.
Nonnegative separate prices yield at most $4l$, and a bundle alone at most $3H$, even
when buying at zero surplus is allowed. A mixed menu offers both singles and a bundle
priced at no more than their sum. With strict choices its revenue is always below
$2H+2l$, but comes arbitrarily close. This supremum strictly beats both simpler menus.
Its ratio to their better benchmark is at most $7/6$, with equality exactly at $4l=3H$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 16.2, p. 297, compares item sales.
The strict-menu premium in this three-customer market is proved here. -/
theorem premium (H l : ℝ) (positive : 0 < l) (special : l < H) (balanced : H < 2 * l) :
    let single := fun t : ℝ => (if t≤H then t else 0) + (if t≤l then t else 0)
    let bundle := fun t : ℝ => (if t≤H then 2 * t else 0) + (if t≤2 * l then t else 0)
    let W := 2 * H + 2 * l
    let sale := {z : ℝ | ∃ p q r : ℝ, 0≤p ∧ 0≤q ∧ 0≤r ∧ r≤p + q ∧ ∃ i j k : Fin 4,
      wants H 0 p q r i ∧ wants 0 H p q r j ∧ wants l l p q r k ∧
      z=(![0, p, q, r] : Fin 4 → ℝ) i + (![0, p, q, r] : Fin 4 → ℝ) j+
        (![0, p, q, r] : Fin 4 → ℝ) k}
    IsGreatest {z | ∃ p≥0,∃ q≥0, z=single p + single q} (4 * l) ∧
      IsGreatest {z | ∃ p≥0, z=bundle p} (3 * H) ∧ IsLUB sale W ∧ W ∉ sale ∧
      max (4 * l) (3 * H)<W ∧ W / max (4 * l) (3 * H) ≤ 7 / 6 ∧
      (W / max (4 * l) (3 * H)=7 / 6 ↔ 4 * l=3 * H) := by
  intro single bundle W sale
  have hp := positive.trans special
  have one p : single p ≤ 2 * l := by dsimp [single]; split_ifs <;> linarith
  have bnd p : bundle p ≤ 3 * H := by dsimp [bundle]; split_ifs <;> linarith
  have limit x y (xp : 0 ≤ x) (yp : 0 ≤ y) (tot : 0 < x + y) p q r i
      (h : wants x y p q r i) : (![0, p, q, r] : Fin 4 → ℝ) i < x + y := by
    fin_cases i
    · exact tot
    all_goals have v := h 0 (by decide); dsimp at v ⊢; linarith only [v, xp, yp]
  have strict z (mem : z ∈ sale) : z<W := by
    obtain ⟨p, q, r, _, _, _, _, i, j, k, a, b, c, rfl⟩ := mem
    dsimp [W]; linarith only [limit H 0 hp.le le_rfl (by linarith) _ _ _ i a,
      limit 0 H le_rfl hp.le (by linarith) _ _ _ j b, limit l l positive.le positive.le
        (by linarith) _ _ _ k c]
  have approach v (lt : v<W) : ∃ z ∈ sale, v<z := by
    let e := min ((W - v) / 4) (min l (H - l))
    have ep : 0<e := lt_min (by linarith) (lt_min positive (sub_pos.mpr special))
    have small := min_le_left ((W - v) / 4) (min l (H - l))
    have e1 : e ≤ l := (min_le_right ..).trans (min_le_left ..)
    have e2 : e ≤ H - l := (min_le_right ..).trans (min_le_right ..)
    change e ≤ _ at small
    refine ⟨W - 3 * e,⟨H - e, H - e, 2 * l - e, by linarith, by linarith, by linarith, by linarith,
      1, 2, 3, ?_, ?_, ?_, ?_⟩, by linarith only [small, ep]⟩
    · intro j ne; fin_cases j <;> first | exact (ne rfl).elim | norm_num; linarith
    · intro j ne; fin_cases j <;> first | exact (ne rfl).elim | norm_num; linarith
    · intro j ne; fin_cases j <;> first | exact (ne rfl).elim | norm_num; linarith
    · dsimp [W]; ring
  have mx : 0<max (4 * l) (3 * H) := (show 0<4 * l by linarith).trans_le (le_max_left ..)
  refine ⟨⟨⟨l, positive.le, l, positive.le, ?_⟩, ?_⟩,⟨⟨H, hp.le, ?_⟩, ?_⟩,
    ⟨fun z mem => (strict z mem).le, ?_⟩, fun mem => (lt_irrefl W) (strict W mem), ?_, ?_, ?_⟩
  · simp [single, special.le]; ring
  · rintro _ ⟨p, _, q, _, rfl⟩; linarith only [one p, one q]
  · simp [bundle, balanced.le]; ring
  · rintro _ ⟨p, _, rfl⟩; exact bnd _
  · intro y upper; by_contra! yW; obtain ⟨z, mem, large⟩ := approach y yW
    exact large.not_ge (upper mem)
  · dsimp [W]; exact max_lt (by linarith) (by linarith)
  · rw [div_le_iff₀ mx]; dsimp [W]; rcases le_total (4 * l) (3 * H) with le|le <;>
      simp only [max_eq_right, max_eq_left, *] <;> linarith
  · rw [div_eq_iff mx.ne']; dsimp [W]; rcases le_total (4 * l) (3 * H) with le|le <;>
      simp only [max_eq_right, max_eq_left, *] <;> constructor <;> intro e <;> linarith

end MathlibExt.GameTheory.StrictMixedBundling
