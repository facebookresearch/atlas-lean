/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Separating observationally equivalent levies by a demand shift -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.QualityTaxWedge

/-- **Interior quantity response under a hybrid levy.** The seller keeps fraction $s$
of sales and pays $t$ per unit. At demand intercept $A$, take the interior quantity
shown below and quality $sQ$ as the response schedule. The item's price is $A+sQ-Q$.
Only positive retained fractions no larger than one, nonnegative charges and positive
observed quantities are used; this definition does not claim an interior solution for
arbitrary inputs. Public revenue excludes the seller's retained receipts.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns individual
incentives. The interior response is an input to the identification problem here. -/
def quantity (A s t : ℝ) := (s * A - t) / (s * (2 - s))

/-- **A continuum of levies matches two observables, but a demand shift separates them.**
Fix a positive target quantity $q$, a fraction $0<r<1$ and a strictly positive demand
increase $D$. Start at intercept $(2-r)q$. Across retained fractions $0<s≤1$ and
unit charges $t≥0$, observing volume $q$ and revenue $(1-r)q^2$ leaves exactly the
fractions $r≤s≤1$, each paired with one unit charge. Their qualities range from $rq$
to $q$ although observed receipts do not change. Under the same levy after the demand
increase, the change in quantity ranges over precisely $[D/(2-r),D]$. Each observed
change in that interval identifies both levy parameters, including at the endpoints.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
choices. The policy ambiguity and its identification by a second market are derived here. -/
theorem experiment (q r D : ℝ) (volume : 0 < q) (base : r ∈ Set.Ioo 0 1) (rise : 0 < D) :
    let A := (2 - r) * q
    let fits := fun s t : ℝ => let x := quantity A s t
      s ∈ Set.Ioc (0 : ℝ) 1 ∧ 0≤t ∧ x=q ∧ (1 - s) * (A + s * x - x) * x + t * x=(1 - r) * q ^ 2
    let charge := fun s : ℝ => s * (s - r) * q
    (∀ s t, fits s t ↔ s ∈ Set.Icc r 1 ∧ t=charge s) ∧
      ∀ y : ℝ, ((∃ s t, fits s t ∧ quantity (A + D) s t - q=y) ↔ y ∈ Set.Icc (D / (2 - r)) D) ∧
        ∀ s t, fits s t → quantity (A + D) s t - q=y → s=2 - D / y ∧ t=charge (2 - D / y) := by
  intro A fits charge
  have rd : 0<2 - r := by linarith only [base.2]
  have char s t : fits s t ↔ s ∈ Set.Icc r 1 ∧ t=charge s := by
    constructor
    · rintro ⟨hs, nn, x, _⟩
      have den := mul_pos hs.1 (show 0<2 - s by linarith only [hs.2])
      have id := (div_eq_iff den.ne').1 x
      have eq : t=charge s := by dsimp [A] at id; dsimp [charge]; linarith only [id]
      refine ⟨⟨?_, hs.2⟩, eq⟩; by_contra! no; rw [eq] at nn
      exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs.1 (sub_neg.mpr no)) volume).not_ge nn
    · rintro ⟨hs, rfl⟩; have pp := base.1.trans_le hs.1
      have den := mul_pos pp (show 0<2 - s by linarith only [hs.2])
      have x : quantity A s (charge s)=q := (div_eq_iff den.ne').2 (by dsimp [A, charge]; ring)
      refine ⟨⟨pp, hs.2⟩, mul_nonneg (mul_nonneg pp.le (sub_nonneg.mpr hs.1)) volume.le, x, ?_⟩
      rw [x]; dsimp [A, charge]; ring
  have delta s (hs : s ∈ Set.Icc r 1) : quantity (A + D) s (charge s) - q=D / (2 - s) := by
    have pp := base.1.trans_le hs.1; have room : 0<2 - s := by linarith only [hs.2]
    dsimp [quantity, A, charge]; field_simp; ring
  refine ⟨char, ?_⟩; intro y; constructor
  · constructor
    · rintro ⟨s, t, ok, eq⟩; obtain ⟨hs, rfl⟩ := (char s t).1 ok; rw [delta s hs] at eq
      have room : 0<2 - s := by linarith only [hs.2]
      rw [← eq]; constructor
      · exact div_le_div_of_nonneg_left rise.le room (by linarith only [hs.1])
      · apply (div_le_iff₀ room).2
        nlinarith only [mul_nonneg rise.le (sub_nonneg.mpr hs.2)]
    · rintro ⟨lo, hi⟩; have yp := (div_pos rise rd).trans_le lo
      let s := 2 - D / y
      have sy : (2 - s) * y=D := by dsimp [s]; rw [sub_sub_cancel, div_mul_cancel₀ _ yp.ne']
      have hs : s ∈ Set.Icc r 1 := by
        constructor
        · by_contra! no; have l := (div_le_iff₀ rd).1 lo
          nlinarith only [l, sy, mul_pos (sub_pos.mpr no) yp]
        · by_contra! no; nlinarith only [hi, sy, mul_pos (sub_pos.mpr no) yp]
      refine ⟨s, charge s, (char ..).2 ⟨hs, rfl⟩, ?_⟩; rw [delta s hs]
      apply (div_eq_iff (by linarith only [hs.2] : 2 - s≠0)).2; linarith only [sy]
  · intro s t ok eq; obtain ⟨hs, rfl⟩ := (char ..).1 ok; rw [delta s hs] at eq
    have room : 0<2 - s := by linarith only [hs.2]
    have yp := (div_pos rise room).trans_eq eq; have sy := (div_eq_iff room.ne').1 eq
    have d : D / y=2 - s := (div_eq_iff yp.ne').2 (by linarith only [sy])
    rw [d, sub_sub_cancel]; exact ⟨rfl, rfl⟩

end MathlibExt.GameTheory.QualityTaxWedge
