/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Countable.Defs
public import MathlibExt.GroupTheory.AmenableGroup
public import MathlibExt.GroupTheory.RightFolnerSequence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The countable Følner criterion

A countable group satisfies the left Følner condition if and only if it admits a right
Følner sequence. Inversion converts left boundaries to right boundaries. A countable
exhaustion and tolerances tending to zero give the forward implication; the converse
inverts a sequence element whose boundaries are small on a finite test set.

## Main results

* `MathlibExt.GroupTheory.CountableFolnerCriterionWanted.countable_folner_criterion`:
  the equivalence between amenability and existence of a right Følner sequence
  for a countable group.

## References

Source: T. G. Ceccherini-Silberstein, A. Machì and F. Scarabotti, *Amenable groups and
cellular automata*, Annales de l'Institut Fourier 49 (1999), §4, Theorem 2, p. 678
(left finite-set criterion).

Source: T. Ceccherini-Silberstein and M. Coornaert, *Linear cellular automata: Garden of
Eden Theorem, L-surjunctivity and group rings*, Algebra and Discrete Mathematics, no. 2
(2006), §1.4, pp. 26–27 (countable criterion with left translates; the finite test set
in (1.2) must be nonempty).

Source: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and
new*, arXiv:1707.08898v2, §5.1, Definition 5.1 and (5.1)–(5.3) (right translates).
-/

@[expose] public section

open Filter
open scoped Pointwise symmDiff Topology

namespace MathlibExt.GroupTheory.CountableFolnerCriterionWanted

private theorem boundaryRatio_inv {G : Type*} [Group G] [DecidableEq G]
    (A : Finset G) (g : G) :
    RightFolner.boundaryRatio A⁻¹ g = (((g⁻¹ • A) ∆ A).card : ℝ) / A.card := by
  have ht : RightFolner.translate A⁻¹ g = (g⁻¹ • A)⁻¹ := by
    rw [Finset.inv_smul_finset_distrib, inv_inv]
    ext x
    simp [RightFolner.translate, Finset.smul_finset_def]
  have hi : ((g⁻¹ • A) ∆ A)⁻¹ = (g⁻¹ • A)⁻¹ ∆ A⁻¹ :=
    Finset.image_symmDiff _ _ inv_injective
  rw [RightFolner.boundaryRatio, ht, ← hi, Finset.card_inv, Finset.card_inv]

/-- **A countable group is amenable exactly when it admits a right Følner sequence.**
Here amenability is the left Følner condition. The sequence consists of nonempty finite
sets $F_n$ such that $|F_n g \mathbin{\triangle} F_n|/|F_n|$ tends to zero for each fixed
$g \in G$.

Source: T. G. Ceccherini-Silberstein, A. Machì and F. Scarabotti, *Amenable groups and
cellular automata*, Annales de l'Institut Fourier 49 (1999), §4, Theorem 2, p. 678
(left finite-set criterion).

Source: T. Ceccherini-Silberstein and M. Coornaert, *Linear cellular automata: Garden of
Eden Theorem, L-surjunctivity and group rings*, Algebra and Discrete Mathematics, no. 2
(2006), §1.4, pp. 26–27 (countable criterion with left translates; the finite test set
in (1.2) must be nonempty).

Source: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and
new*, arXiv:1707.08898v2, §5.1, Definition 5.1 and (5.1)–(5.3) (right translates). -/
public theorem countable_folner_criterion (G : Type*) [Group G] [Countable G]
    [DecidableEq G] :
    IsAmenable G ↔ ∃ F : ℕ → Finset G, RightFolner.IsRightFolnerSequence F
    := by
  cases Subsingleton.elim (inferInstance : DecidableEq G) (Classical.decEq G)
  classical
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_surjective_nat G
    let K (n : ℕ) := (Finset.range (n + 1)).image (fun i ↦ (e i)⁻¹)
    have hex (n : ℕ) : ∃ A : Finset G, A.Nonempty ∧
        ∀ g ∈ K n, (((g • A) ∆ A).card : ℝ) / A.card < 1 / ((n : ℝ) + 1) :=
      h (K n) (1 / ((n : ℝ) + 1))
        (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
    choose A hA hbound using hex
    refine ⟨fun n ↦ (A n)⁻¹, fun n ↦ (hA n).inv, fun g ↦ ?_⟩
    obtain ⟨i, rfl⟩ := he g
    apply squeeze_zero'
      (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop i] with n hn
    change RightFolner.boundaryRatio (A n)⁻¹ (e i) ≤ _
    rw [boundaryRatio_inv]
    exact (hbound n _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)).le
  · rintro ⟨F, hF⟩ K ε hε
    obtain ⟨n, hn⟩ := (hF.eventually_boundaryRatio_lt K⁻¹ hε).exists
    refine ⟨(F n)⁻¹, (hF.1 n).inv, fun g hg ↦ ?_⟩
    have hi : RightFolner.boundaryRatio (F n) g⁻¹ =
        (((g • (F n)⁻¹) ∆ (F n)⁻¹).card : ℝ) / ((F n)⁻¹).card := by
      simpa only [inv_inv] using boundaryRatio_inv (F n)⁻¹ g⁻¹
    rw [← hi]
    exact hn g⁻¹ (Finset.inv_mem_inv hg)

end MathlibExt.GroupTheory.CountableFolnerCriterionWanted
