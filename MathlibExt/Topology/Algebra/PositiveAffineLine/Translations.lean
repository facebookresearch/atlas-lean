/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.PositiveAffineLine.Coordinates
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic

/-!
# The characteristic translation subgroup
-/

public noncomputable section
open Function Topology Real
namespace Topology.PositiveAffineLine
open scoped Topology.PositiveAffineLine commutatorElement

/-- **The translation $x \mapsto x + b$**, that is `pair b 0`. -/
abbrev tr (b : ℝ) := pair b 0
/-- **The dilation $x \mapsto e^t x$**, that is `pair 0 t`. -/
abbrev dl (t : ℝ) := pair 0 t

lemma tr_add (x y : ℝ) : tr (x+y) = tr x * tr y :=
  (SemidirectProduct.inl (φ := dilations)).map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
lemma dl_add (x y : ℝ) : dl (x+y) = dl x * dl y :=
  (SemidirectProduct.inr (φ := dilations)).map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
lemma decompose (b t : ℝ) : pair b t = tr b * dl t :=
  SemidirectProduct.mk_eq_inl_mul_inr (φ := dilations)
    (Multiplicative.ofAdd t) (Multiplicative.ofAdd b)
lemma conj_tr (t b : ℝ) : dl t * tr b * (dl t)⁻¹ = tr (exp t*b) := by
  have h := SemidirectProduct.inl_aut (φ := dilations) (Multiplicative.ofAdd t)
    (Multiplicative.ofAdd b)
  rw [map_inv] at h; exact h.symm

lemma conjugate_translation (g : Aff) (x : ℝ) : g * tr x * g⁻¹ = tr (exp (time g)*x) := by
  conv_lhs => rw [← pair_eta g,decompose, mul_inv_rev]
  simp only [mul_assoc]
  rw [← mul_assoc (dl _) (tr x),← mul_assoc (dl _ * tr x),conj_tr]
  simp [tr,mul_pair,inv_pair]

lemma doubling_commutator (b : ℝ) : ⁅dl (log 2),tr b⁆ = tr b := by
  rw [commutatorElement_def,conj_tr]; simp [tr,inv_pair,mul_pair,exp_log]; ring_nf

lemma time_comm (a b : Aff) : time ⁅a,b⁆ = 0 := by
  change ((SemidirectProduct.rightHom : Aff →* Multiplicative ℝ) ⁅a,b⁆).toAdd = 0
  rw [map_commutatorElement,(Commute.all _ _).commutator_eq]; rfl

/-- **The translations in the positive affine group are exactly its commutator subgroup.**
The commutator subgroup equals the kernel of the log-slope projection. Every translation is
already a single commutator with the fixed dilation of slope two.

Source: Derived here for the connected-group example requested in the problem posed as an exercise
in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.8x, printed p. 147.
-/
theorem translation_kernel : commutator Aff = (SemidirectProduct.rightHom : Aff →* _).ker ∧
    ∀ b : ℝ, ⁅dl (log 2),tr b⁆ = tr b := by
  refine ⟨le_antisymm ?_ ?_,doubling_commutator⟩
  · exact Group.Abelianization.commutator_le_ker _
  · intro g hg; change time g = 0 at hg
    rw [← pair_eta g,hg]; change tr (shift g) ∈ _
    rw [← doubling_commutator]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma time_translation_image (f : Aff →* Aff) (b : ℝ) : time (f (tr b)) = 0 := by
  rw [← doubling_commutator b,map_commutatorElement]; exact time_comm ..

end Topology.PositiveAffineLine
