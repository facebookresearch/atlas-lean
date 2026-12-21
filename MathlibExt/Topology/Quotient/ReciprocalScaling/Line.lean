/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.ContinuousMap.T0Sierpinski
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic

/-!
# The multiplicative real line and its two orbit labels
-/

public noncomputable section
open Set Function Filter Topology
namespace Topology.ReciprocalScaling

/-- **Orbit space of the line.** The quotient of $\mathbb R$ by multiplication by nonzero reals. -/
abbrev LineQ := Quotient (MulAction.orbitRel ℝˣ ℝ)

lemma line_test (x y : ℝ) : (Quotient.mk _ x : LineQ) = Quotient.mk _ y ↔ (x = 0 ↔ y = 0) := by
  rw [Quotient.eq]; constructor
  · rintro ⟨t,rfl⟩; change (t.val*y = 0 ↔ y = 0); simp
  · intro h; by_cases hy : y = 0
    · obtain rfl := hy; rw [h.mpr rfl]
    · have hx := mt h.mp hy; use Units.mk0 (x/y) (div_ne_zero hx hy)
      change x/y*y = x; exact div_mul_cancel₀ x hy

lemma line_stabilizer (x : ℝ) : MulAction.stabilizer ℝˣ x = if x = 0 then ⊤ else ⊥ := by
  split_ifs with h
  · subst x; ext t; simp [MulAction.mem_stabilizer_iff]
  · exact Module.stabilizer_units_eq_bot_of_ne_zero ℝ h

lemma nonzero_in_open {U : Set ℝ} (h : IsOpen U) (z : 0 ∈ U) : ∃ x ∈ U, x ≠ 0 := by
  obtain ⟨x,hx⟩ := (dense_compl_singleton (0:ℝ)).inter_open_nonempty U h ⟨0,z⟩
  exact ⟨x,hx.1,hx.2⟩

private def nonzeroLabel : LineQ → Prop := Quotient.lift (fun x : ℝ => x ≠ 0)
  (fun _ _ h => propext (not_congr ((line_test ..).mp (Quotient.sound h))))

private def representative (p : Prop) : LineQ := by
  classical exact Quotient.mk _ (if p then (1 : ℝ) else 0)

private lemma continuous_rep : Continuous representative := by
  classical
  apply continuous_def.mpr; intro U h
  by_cases z : (Quotient.mk _ (0:ℝ) : LineQ) ∈ U
  · have op := h.preimage
      (continuous_quotient_mk' : Continuous (Quotient.mk (MulAction.orbitRel ℝˣ ℝ)))
    obtain ⟨x,hx,n⟩ := nonzero_in_open op z
    have one : (Quotient.mk _ (1:ℝ) : LineQ) ∈ U := by
      rw [← (line_test x 1).mpr (by simp [n])]; exact hx
    have all : representative ⁻¹' U = univ := eq_univ_of_forall fun p => by
      by_cases hp : p <;> simp [representative,hp,z,one]
    rw [all]; exact isOpen_univ
  · by_cases k : (Quotient.mk _ (1:ℝ) : LineQ) ∈ U
    · have eq : representative ⁻¹' U = {True} := by
        ext p; by_cases hp : p <;> simp [representative,hp,k,z]
      rw [eq]; exact isOpen_singleton_true
    · have eq : representative ⁻¹' U = ∅ := by
        ext p; by_cases hp : p <;> simp [representative,hp,k,z]
      rw [eq]; exact isOpen_empty

/-- **The orbit space of nonzero real scalars acting on the line is the Sierpiński space.**
The zero orbit is closed and its only open neighborhood is the whole quotient. All nonzero
reals form one open orbit. The stabilizer is the full unit group at zero and trivial elsewhere.

Source: Finding the orbits and stabilizers and recognizing this quotient is posed as an exercise
in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.5x, printed p. 158.
-/
theorem line_quotient : ∃ e : LineQ ≃ₜ Prop, (∀ x : ℝ, e (Quotient.mk _ x) = (x ≠ 0)) ∧
    ∀ x : ℝ, MulAction.stabilizer ℝˣ x = if x = 0 then ⊤ else ⊥ := by
  classical
  refine ⟨{ toFun := nonzeroLabel, invFun := representative, left_inv := ?_, right_inv := ?_,
            continuous_toFun := ?_, continuous_invFun := continuous_rep },
    fun _ => rfl,line_stabilizer⟩
  · intro q; induction q using Quotient.inductionOn with | _ x =>
      apply (line_test _ x).mpr; by_cases h : x = 0 <;> simp [nonzeroLabel,h]
  · intro p; by_cases hp : p <;> simp [representative,nonzeroLabel,hp]
  · apply continuous_coinduced_dom.mpr
    exact continuous_Prop.mpr (isOpen_ne_fun continuous_id continuous_const)

end Topology.ReciprocalScaling
