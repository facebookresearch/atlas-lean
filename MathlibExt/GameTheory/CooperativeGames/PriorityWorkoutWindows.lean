/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Two consent windows identify a priority settlement -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PriorityWorkoutWindows

/-- **Both claimants approve a proposed reorganization.** With estate $x$ and senior
face $D$, liquidation delivers $\min(x,D)$ to the senior and the balance to the junior.
Reorganization adds known fixed surplus $g$ and pays the senior a fraction $a$ of the
new estate. Either claimant can insist instead on its own liquidation payment.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, describes creditor
claims on a limited estate. The absolute priority and reorganization rules are defined here. -/
def consent (a g D x : ℝ) := min x D≤a * (x + g) ∧ x - min x D≤(1 - a) * (x + g)

/-- **Every two separated consent windows identify one priority workout.** Given
$0<L<A<B$, there is exactly one division fraction $0<a<1$, surplus $g>0$ and senior
face $D$ strictly between $L$ and $A$ for which all nonnegative estates $x$ support
unanimous consent precisely on $[0,L]$ and $[A,B]$. The inverse uses only the yes/no
consent window, not the claimants' payments at any estate. The upper bound on $D$
places the second observed window beyond the priority switch and the lower bound puts
the first one below it; neither the face nor the division fraction is observed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, concerns bankruptcy
allocations. The consent windows under priority and their inverse design are proved here. -/
theorem recover (L A B : ℝ) (first : 0 < L) (gap : L < A) (width : A < B) :
    let fits := fun a g D : ℝ => a ∈ Set.Ioo 0 1 ∧ 0<g ∧ D ∈ Set.Ioo L A ∧ ∀ x≥0,
      (consent a g D x ↔ x≤L ∨ x ∈ Set.Icc A B)
    ∃ a g D, fits a g D ∧ ∀ b h E, fits b h E → b=a ∧ h=g ∧ E=D := by
  intro fits
  let W := B - A; have wp : 0<W := sub_pos.mpr width
  let r := Real.sqrt (L ^ 2 + 4 * W * L)
  have r2 : r ^ 2=L ^ 2 + 4 * W * L := Real.sq_sqrt (by positivity)
  have rg : L<r := by
    have nn : 0≤r := Real.sqrt_nonneg _
    nlinarith only [nn, r2, mul_pos wp first, first, sq_nonneg (r - L)]
  let a := 2 * L / (L + r); have rd : 0<L + r := by linarith
  have ap : 0<a := div_pos (by linarith) rd
  have au : a<1 := (div_lt_one rd).2 (by linarith only [rg])
  have root : W * a ^ 2=(1 - a) * L := by dsimp [a]; field_simp; nlinarith only [r2]
  let g := W * a; let D := a * (A + g)
  have gp : 0<g := mul_pos wp ap
  have eq : a * g=(1 - a) * L := by dsimp [g]; linarith only [root]
  have DL : L<D := by dsimp [D]; nlinarith only [eq, mul_pos ap (sub_pos.mpr gap)]
  have DA : D<A := by dsimp [D]; nlinarith only [eq, mul_pos (sub_pos.mpr au) (sub_pos.mpr gap)]
  have top : a * (B + g)=D + g := by dsimp [D, g, W]; ring
  refine ⟨a, g, D,⟨⟨ap, au⟩, gp,⟨DL, DA⟩, ?_⟩, ?_⟩
  · intro x xn; dsimp [consent]; rcases le_or_gt x D with low|high
    · rw [min_eq_left low]; have non := mul_nonneg (sub_nonneg.mpr au.le) (add_nonneg xn gp.le)
      have iff : x≤a * (x + g) ↔ x≤L := by
        constructor
        · intro yes; by_contra! no
          nlinarith only [yes, eq, mul_pos (sub_pos.mpr au) (sub_pos.mpr no)]
        · intro yes; nlinarith only [eq, mul_nonneg (sub_nonneg.mpr au.le) (sub_nonneg.mpr yes)]
      rw [iff]; constructor
      · exact fun p => Or.inl p.1
      · rintro (y|y)
        · exact ⟨y, by linarith only [non]⟩
        · linarith only [low, DA, y.1]
    · rw [min_eq_right high.le]; have outside : ¬x≤L := by linarith only [DL, high]
      rw [or_iff_right outside]; change _ ↔ A≤x ∧ x≤B
      constructor
      · rintro ⟨lo, hi⟩; constructor
        · by_contra! no; dsimp [D] at lo; nlinarith only [lo, mul_pos ap (sub_pos.mpr no)]
        · by_contra! no; nlinarith only [top, hi, mul_pos ap (sub_pos.mpr no)]
      · rintro ⟨lo, hi⟩; constructor
        · dsimp [D]; nlinarith only [mul_nonneg ap.le (sub_nonneg.mpr lo)]
        · nlinarith only [top, mul_nonneg ap.le (sub_nonneg.mpr hi)]
  · rintro b h E ⟨br, hp, er, f⟩
    have near t u (hu : 0<u) (ht : 0<t) : ∃ e : ℝ, 0<e ∧ e<u ∧ e<t :=
      ⟨min u t / 2, by positivity, by linarith only [min_le_left u t, lt_min hu ht],
        by linarith only [min_le_right u t, lt_min hu ht]⟩
    have atL := ((f L first.le).2 (Or.inl le_rfl)).1
    rw [min_eq_left er.1.le] at atL
    have bindL : b * h=(1 - b) * L := by
      by_contra ne; have gt : 0<b * (L + h) - L := by
        by_contra! stop; apply ne; nlinarith only [atL, stop]
      obtain ⟨e, ep, ee, es⟩ := near _ _ (sub_pos.mpr er.1) gt
      have loc : L + e<E := by linarith
      have yes : consent b h E (L + e) := by
        dsimp [consent]; rw [min_eq_left loc.le]; constructor
        · nlinarith only [es, mul_nonneg br.1.le ep.le]
        · have p := mul_nonneg (sub_nonneg.mpr br.2.le) (show 0≤L + e + h by linarith); linarith
      rcases (f _ (by linarith)).1 yes with z|z
      · linarith only [z, ep]
      · linarith only [loc, er.2, z.1]
    have ba := (f A (by linarith)).2 (Or.inr ⟨le_rfl, width.le⟩)
    have bb := (f B (by linarith)).2 (Or.inr ⟨width.le, le_rfl⟩)
    dsimp [consent] at ba bb; rw [min_eq_right er.2.le] at ba
    rw [min_eq_right (er.2.trans width).le] at bb
    have bindA : E=b * (A + h) := by
      by_contra ne; have spare := sub_pos.mpr (lt_of_le_of_ne ba.1 ne)
      obtain ⟨e, ep, ee, es⟩ := near _ _ (sub_pos.mpr er.2) spare
      have above : E<A - e := by linarith
      have yes : consent b h E (A - e) := by
        dsimp [consent]; rw [min_eq_right above.le]; constructor <;>
          nlinarith only [es, ba.2, mul_pos (sub_pos.mpr br.2) ep, mul_pos br.1 ep]
      rcases (f _ (by linarith only [above, er.1, first])).1 yes with z|z
      · linarith only [above, er.1, z]
      · linarith only [z.1, ep]
    have bindB : b * (B + h)=E + h := by
      by_contra ne; have spare : 0<E + h - b * (B + h) := by
        by_contra! stop; apply ne; nlinarith only [bb.2, stop]
      let e := (E + h - b * (B + h)) / 2; have ep : 0<e := by dsimp [e]; linarith
      have yes : consent b h E (B + e) := by
        dsimp [consent]; rw [min_eq_right (by linarith only [er.2, width, ep] : E≤B + e)]
        constructor <;> nlinarith only [bb.1, mul_pos br.1 ep, mul_pos (sub_pos.mpr br.2) ep,
          show 2 * e=E + h - b * (B + h) by dsimp [e]; ring, ep]
      rcases (f _ (by linarith)).1 yes with z|z
      · linarith only [z, ep, gap, width]
      · linarith only [z.2, ep]
    have hval : h=W * b := by dsimp [W]; linarith only [bindA, bindB]
    rw [hval] at bindL
    have unique : b=a := by
      have z : (b - a) * (W * (a + b) + L)=0 := by nlinarith only [root, bindL]
      have positive := add_pos (mul_pos wp (add_pos ap br.1)) first
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right positive.ne')
    subst b; exact ⟨rfl, hval, by dsimp [D, g]; rw [bindA, hval]⟩

end MathlibExt.GameTheory.PriorityWorkoutWindows
