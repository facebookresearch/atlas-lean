/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Separation.SorgenfreyAntidiagonal.Supports
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Separation.GDelta
import Mathlib.Tactic

/-!
# Separable dense labels and what happens when the unused labels are filled in
-/

public noncomputable section
open Set Metric Function Counterexample.SorgenfreyLine
open scoped SorgenfreyLine Function
namespace Topology.SorgenfreyAntidiagonal

-- No separation of two dense colors can survive a completion to a full two-coloring of ℝ.
lemma full_dense_obstruction (c : ℝ) {A : Set ℝ} (ha : Dense A) (hb : Dense Aᶜ) :
    ¬ SeparatedNhds (point c '' A) (point c '' Aᶜ) := by
  intro h; obtain ⟨g, k⟩ := (full_partition c A).mp h
  obtain ⟨x, hx, hc⟩ := (ha.inter_of_Gδ g k hb).nonempty; exact hc hx

private lemma translate_dense (a : ℝ) : Dense (range (fun q : ℚ => (q : ℝ) + a)) :=
  (Homeomorph.addRight a).surjective.denseRange.comp Rat.denseRange_cast
    (continuous_id.add continuous_const)

private lemma translates_disjoint {a : ℝ} (ha : Irrational a) :
    Disjoint (range ((↑) : ℚ → ℝ)) (range (fun q : ℚ => (q : ℝ) + a)) := by
  apply disjoint_left.mpr; rintro _ ⟨q, rfl⟩ ⟨r, e⟩
  exact (ha.ratCast_add r) ⟨q, e.symm⟩

/-- **Two dense countable label sets separate, but no complete two-color extension separates.**
For any irrational $a$, mark the rational labels and their translate $\mathbb Q+a$ on the same
Sorgenfrey antidiagonal. They have disjoint open neighborhoods, although no common positive
box width separates them. For every $D$ containing the rationals and disjoint from their
translate, the two sets labeled by $D$ and $\mathbb R\setminus D$ do not have disjoint open
neighborhoods.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problems 20.38.1–3, printed p. 111. -/
theorem dense_pair (c a : ℝ) (ha : Irrational a) :
    let A := range ((↑) : ℚ → ℝ)
    let B := range (fun q : ℚ => (q : ℝ) + a)
    SeparatedNhds (point c '' A) (point c '' B) ∧
      (∀ r > 0, ¬ Disjoint (tube c A (fun _ => r)) (tube c B (fun _ => r))) ∧
      ∀ D : Set ℝ, A ⊆ D → Disjoint D B → ¬ SeparatedNhds (point c '' D) (point c '' Dᶜ) := by
  intro A B
  refine ⟨countable_pair c (countable_range _) (countable_range _) (translates_disjoint ha),
    fun _ hr => no_uniform_width c (range_nonempty _) (translate_dense a) hr, ?_⟩
  intro D hD dis; exact full_dense_obstruction c (Rat.denseRange_cast.mono hD)
    ((translate_dense a).mono (disjoint_left.mp dis.symm))

/-- **The irrational labels separate from one rational label but not from all rational labels.**
On any translated antidiagonal, all irrational labels can be separated by open plane
neighborhoods from the single label $0$. They cannot be separated from the full rational set.

Source: The original example request is posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problems 20.38.1–3, printed p. 111. The second clause at $c=0$ is already pinned Mathlib's
`Counterexample.SorgenfreyLine.not_separatedNhds_rat_irrational_antidiag`. The single-label
comparison and translated statement are derived here. -/
theorem irrational_contrast (c : ℝ) :
    SeparatedNhds (point c '' {x : ℝ | Irrational x}) (point c '' {0}) ∧
    ¬ SeparatedNhds (point c '' {x : ℝ | Irrational x}) (point c '' range ((↑) : ℚ → ℝ)) := by
  let A := {x : ℝ | Irrational x}
  have dis : Disjoint A {0} := by rw [disjoint_singleton_right]; simp [A]
  refine ⟨(separation_iff c dis).mpr ⟨?_,
    Set.Countable.isGδ_compl ((countable_singleton (0 : ℝ)).preimage Subtype.val_injective)⟩, ?_⟩
  · unfold relativeFσ; apply IsClosed.isGδ
    have e : ((Subtype.val : (A ∪ {0} : Set ℝ) → ℝ) ⁻¹' A)ᶜ = Subtype.val ⁻¹' {(0 : ℝ)} := by
      ext ⟨x, hx⟩; rcases hx with h | h
      · have ne : x ≠ 0 := fun e => (disjoint_singleton_right.mp dis) (e ▸ h)
        simp [h, ne]
      · rw [mem_singleton_iff] at h; subst x; simp [disjoint_singleton_right.mp dis]
    rw [e]; exact isClosed_singleton.preimage continuous_subtype_val
  · intro sep; exact full_dense_obstruction c Rat.denseRange_cast dense_irrational sep.symm

lemma dense_colors (c a : ℝ) (ha : Irrational a) :
    let A (k : ℤ) := range (fun q : ℚ => (q : ℝ) + k * a)
    (∀ i, Dense (A i)) ∧ ∃ U : ℤ → Set (ℝₗ × ℝₗ),
      (∀ i, IsOpen (U i) ∧ point c '' A i ⊆ U i) ∧ Pairwise (Disjoint on U) := by
  intro A; refine ⟨fun k => translate_dense (k * a), ?_⟩
  have h : Pairwise (Disjoint on A) := by
    intro i j ne; apply disjoint_left.mpr; rintro _ ⟨q, rfl⟩ ⟨p, e⟩
    apply (ha.intCast_mul (sub_ne_zero.mpr ne)); refine ⟨p - q, ?_⟩
    push_cast; linear_combination e
  apply (colors_iff c A (fun _ => range_nonempty _) h).mpr
  exact ⟨inferInstance, fun _ =>
    Set.Countable.isGδ_compl ((countable_range _).preimage Subtype.val_injective)⟩

lemma one_way (c : ℝ) :
    HasSeparatingCover (point c '' range ((↑) : ℚ → ℝ)) (point c '' {x : ℝ | Irrational x}) ∧
    ¬ HasSeparatingCover (point c '' {x : ℝ | Irrational x}) (point c '' range ((↑) : ℚ → ℝ)) := by
  let A := range ((↑) : ℚ → ℝ)
  let B := {x : ℝ | Irrational x}
  have dis : Disjoint A B := disjoint_compl_right
  have h : HasSeparatingCover (point c '' A) (point c '' B) :=
    (cover_iff c A B).mpr <| (split_layers dis).mp <|
      Set.Countable.isGδ_compl ((countable_range _).preimage Subtype.val_injective)
  exact ⟨h, fun k => (irrational_contrast c).2 (hasSeparatingCovers_iff_separatedNhds.mp ⟨k,h⟩)⟩

end Topology.SorgenfreyAntidiagonal
