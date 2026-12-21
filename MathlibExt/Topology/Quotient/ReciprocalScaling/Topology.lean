/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.ReciprocalScaling.Orbits
import Mathlib.Tactic

/-!
# Two real charts and the fixed point in the reciprocal orbit quotient
-/

public noncomputable section
open Set Function Topology
namespace Topology.ReciprocalScaling
open scoped Topology.ReciprocalScaling

/-- **Horizontal chart.** The orbit $[(1,u)]$. -/
@[expose]
def horizontal (u : ℝ) := label 1 u
/-- **Vertical chart.** The orbit $[(u,1)]$. -/
@[expose]
def vertical (u : ℝ) := label u 1
/-- **Origin orbit.** The orbit $[(0,0)]$ of the fixed origin. -/
@[expose]
def tip := label 0 0

lemma continuous_label : Continuous (fun p : ℝ × ℝ => label p.1 p.2) := continuous_quotient_mk'
lemma continuous_horizontal : Continuous horizontal :=
  continuous_label.comp (continuous_const.prodMk continuous_id)
lemma continuous_vertical : Continuous vertical :=
  continuous_label.comp (continuous_id.prodMk continuous_const)
lemma horizontal_read (u : ℝ) : product (horizontal u) = u := by simp [horizontal,product_read]
lemma vertical_read (u : ℝ) : product (vertical u) = u := by simp [vertical,product_read]
lemma tip_read : product tip = 0 := by simp [tip,product_read]

lemma to_horizontal {x : ℝ} (y : ℝ) (h : x ≠ 0) : label x y = horizontal (x*y) := by
  apply (plane_orbits ..).mpr; simp [h]
lemma to_vertical (x : ℝ) {y : ℝ} (h : y ≠ 0) : label x y = vertical (x*y) := by
  apply (plane_orbits ..).mpr; simp [h]
lemma across (s t : ℝ) : horizontal s = vertical t ↔ s = t ∧ s ≠ 0 := by
  rw [horizontal,vertical,plane_orbits]; simp; grind
lemma horizontal_tip (s : ℝ) : horizontal s ≠ tip := by simp [horizontal,tip,plane_orbits]
lemma vertical_tip (s : ℝ) : vertical s ≠ tip := by simp [vertical,tip,plane_orbits]

lemma labels_exhaust (q : Orbit) :
    q = horizontal (product q) ∨ q = vertical (product q) ∨ q = tip := by
  induction q using Quotient.inductionOn with | _ p =>
    obtain ⟨x,y⟩ := p; by_cases h : x = 0 <;> by_cases k : y = 0
    · exact Or.inr (Or.inr (by subst x; subst y; rfl))
    · exact Or.inr (Or.inl (to_vertical x k))
    all_goals exact Or.inl (to_horizontal y h)

lemma zero_forces {U : Set Orbit} (op : IsOpen U) (z : tip ∈ U) :
    horizontal 0 ∈ U ∧ vertical 0 ∈ U := by
  have xop : IsOpen ((fun x : ℝ => label x 0) ⁻¹' U) :=
    op.preimage (continuous_label.comp (continuous_id.prodMk continuous_const))
  have yop : IsOpen ((fun y : ℝ => label 0 y) ⁻¹' U) :=
    op.preimage (continuous_label.comp (continuous_const.prodMk continuous_id))
  obtain ⟨x,hx,n⟩ := nonzero_in_open xop z; obtain ⟨y,hy,m⟩ := nonzero_in_open yop z
  exact ⟨(by simpa [to_horizontal 0 n] using hx : horizontal 0 ∈ U),
    (by simpa [to_vertical 0 m] using hy : vertical 0 ∈ U)⟩

/-- **Openness is detected on two real charts and by both axis specializations to the origin.**
An orbit subset is open exactly when its pullbacks under $u\mapsto[(1,u)]$ and
$u\mapsto[(u,1)]$ are open in the usual real line and inclusion of the fixed origin orbit
forces inclusion of both punctured-axis orbits. Containing the origin does not force all
nonzero products to be included.

Source: Derived here in connection with the line action posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.5x, printed p. 158.
-/
theorem open_test (U : Set Orbit) : IsOpen U ↔ IsOpen (horizontal ⁻¹' U) ∧ IsOpen (vertical ⁻¹' U) ∧
    (tip ∈ U → horizontal 0 ∈ U ∧ vertical 0 ∈ U) := by
  constructor
  · intro op
    exact ⟨op.preimage continuous_horizontal,op.preimage continuous_vertical,zero_forces op⟩
  · rintro ⟨a,b,c⟩; apply isOpen_coinduced.mpr; apply isOpen_iff_forall_mem_open.mpr
    rintro ⟨x,y⟩ hp; change label x y ∈ U at hp
    let m (p : ℝ × ℝ) := p.1*p.2; have cm : Continuous m := continuous_fst.mul continuous_snd
    by_cases hx : x ≠ 0
    · refine ⟨{p : ℝ × ℝ | p.1 ≠ 0} ∩ m ⁻¹' (horizontal ⁻¹' U),?_,
        (isOpen_ne_fun continuous_fst continuous_const).inter (a.preimage cm),hx,?_⟩
      · rintro ⟨z,w⟩ ⟨hz,hw⟩; change label z w ∈ U; rw [to_horizontal w hz]; exact hw
      · change horizontal (x*y) ∈ U; rwa [← to_horizontal y hx]
    by_cases hy : y ≠ 0
    · refine ⟨{p : ℝ × ℝ | p.2 ≠ 0} ∩ m ⁻¹' (vertical ⁻¹' U),?_,
        (isOpen_ne_fun continuous_snd continuous_const).inter (b.preimage cm),hy,?_⟩
      · rintro ⟨z,w⟩ ⟨hw,hz⟩; change label z w ∈ U; rw [to_vertical z hw]; exact hz
      · change vertical (x*y) ∈ U; rwa [← to_vertical x hy]
    push Not at hx hy; subst x; subst y
    refine ⟨m ⁻¹' ((horizontal ⁻¹' U) ∩ (vertical ⁻¹' U)),?_,(a.inter b).preimage cm,?_⟩
    · rintro ⟨x,y⟩ ⟨h,k⟩; change label x y ∈ U
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · subst x; subst y; exact hp
      · rw [to_vertical x hy]; exact k
      all_goals rw [to_horizontal y hx]; exact h
    · simpa [m] using c hp

end Topology.ReciprocalScaling
