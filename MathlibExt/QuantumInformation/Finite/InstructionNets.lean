/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.QuantumInformation.Finite.InstructionSet
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Uniform finite nets of instruction words

Dawson and Nielsen, *The Solovay–Kitaev algorithm*, §§3 and 5.1,
https://arxiv.org/abs/quant-ph/0505030. The finite preprocessing table needs a length
bound that is independent of the target unitary. No rate of growth in the tolerance is claimed.
-/

open scoped Matrix.Norms.L2Operator

namespace MathlibExt.QuantumInformation.Finite

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
private abbrev SU (d : ℕ) := Matrix.specialUnitaryGroup (Fin d) ℂ

private theorem totallyBounded_su (d : ℕ) [NeZero d] :
    TotallyBounded (Matrix.specialUnitaryGroup (Fin d) ℂ : Set (Mat d)) := by
  let _ : ProperSpace (Mat d) := FiniteDimensional.proper ℂ _
  refine (isCompact_closedBall (0 : Mat d) 1).totallyBounded.subset ?_
  intro A hA
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (CStarRing.norm_of_mem_unitary hA.1).le

/-- If `G` is an instruction set for $\mathrm{SU}(d)$ and $\varepsilon > 0$, there is `l` such that
every `U` is at operator-norm distance $< \varepsilon$ from the product, in list order, of a word of
at most `l` gates of `G`. Words use only the specified instructions, multiply in list order, and
approximate in the Euclidean operator norm without a phase adjustment. -/
public theorem IsInstructionSet.exists_uniform_word_length {d : ℕ}
    {G : Finset (Matrix.specialUnitaryGroup (Fin d) ℂ)} (hG : IsInstructionSet G)
    {ε : ℝ} (hε : 0 < ε) : ∃ l : ℕ, ∀ U : Matrix.specialUnitaryGroup (Fin d) ℂ,
      ∃ w : List (Matrix.specialUnitaryGroup (Fin d) ℂ),
        w.length ≤ l ∧ (∀ g ∈ w, g ∈ G) ∧ ‖(U : Matrix (Fin d) (Fin d) ℂ) - ↑w.prod‖ < ε := by
  classical
  have hd := hG.two_le
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨T, hT, hf, hc⟩ := Metric.finite_approx_of_totallyBounded (totallyBounded_su d)
    (ε / 2) (half_pos hε)
  let _ := hf.fintype
  have approx (t : T) := hG.exists_word (⟨t.val, hT t.property⟩ : SU d) (half_pos hε)
  choose w hmem hdist using approx
  refine ⟨Finset.univ.sup (fun t : T ↦ (w t).length), fun U ↦ ?_⟩
  obtain ⟨t, ht, hu⟩ := Set.mem_iUnion₂.mp (hc U.property)
  let t' : T := ⟨t, ht⟩
  refine ⟨w t', Finset.le_sup (f := fun t : T ↦ (w t).length) (Finset.mem_univ t'), hmem t', ?_⟩
  have ha : dist (U : Mat d) t < ε / 2 := hu
  have hb : dist t ((w t').prod : Mat d) < ε / 2 := by simpa [dist_eq_norm] using hdist t'
  rw [← dist_eq_norm]
  exact (dist_triangle _ t _).trans_lt ((add_lt_add ha hb).trans_eq (add_halves ε))

open scoped Pointwise

private theorem prod_mem_padded_pow {α : Type*} [Monoid α] [DecidableEq α]
    (G : Finset α) (w : List α) (hw : ∀ g ∈ w, g ∈ G) : w.prod ∈ (insert 1 G) ^ w.length := by
  induction w with
  | nil => simp
  | cons g w ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Finset.mul_mem_mul (Finset.mem_insert_of_mem (hw g (List.mem_cons_self ..)))
      (ih fun a ha ↦ hw a (List.mem_cons_of_mem g ha))

/-- If `G` is an instruction set for $\mathrm{SU}(d)$ and $\varepsilon > 0$, there is `l` such that
every `U` is at operator-norm distance $< \varepsilon$ from an element of $(\{1\} \cup G)^l$. The
pointwise power allows the identity as padding, so words need not have length exactly `l`. -/
public theorem IsInstructionSet.exists_finite_word_net {d : ℕ}
    {G : Finset (Matrix.specialUnitaryGroup (Fin d) ℂ)} (hG : IsInstructionSet G)
    {ε : ℝ} (hε : 0 < ε) : ∃ l : ℕ, ∀ U : Matrix.specialUnitaryGroup (Fin d) ℂ,
      ∃ V ∈ (insert 1 G) ^ l, ‖(U : Matrix (Fin d) (Fin d) ℂ) - ↑V‖ < ε := by
  obtain ⟨l, hl⟩ := hG.exists_uniform_word_length hε
  refine ⟨l, fun U ↦ ?_⟩
  obtain ⟨w, hw, hmem, hdist⟩ := hl U
  exact ⟨w.prod, Finset.pow_subset_pow_right (Finset.mem_insert_self ..) hw
    (prod_mem_padded_pow G w hmem), hdist⟩

end MathlibExt.QuantumInformation.Finite
