/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Separation.SorgenfreyAntidiagonal.Colors
public import MathlibExt.Topology.Separation.SorgenfreyAntidiagonal.Widths
import Mathlib.Topology.Separation.GDelta
import Mathlib.Tactic

/-!
# Dense partitions on Baire supports and countable supports
-/

public noncomputable section
open Set Metric Function Counterexample.SorgenfreyLine
open scoped SorgenfreyLine
namespace Topology.SorgenfreyAntidiagonal

private lemma countable_relative {X : Type*} [TopologicalSpace X] [T1Space X] {A : Set X}
    (hA : A.Countable) (S : Set X) : relativeFσ S A :=
  Set.Countable.isGδ_compl (hA.preimage (Subtype.val_injective (p := (· ∈ S))))

lemma countable_pair (c : ℝ) {A B : Set ℝ} (hA : A.Countable) (hB : B.Countable)
    (dis : Disjoint A B) : SeparatedNhds (point c '' A) (point c '' B) :=
  (separation_iff c dis).mpr ⟨countable_relative hA _, countable_relative hB _⟩

lemma dichotomy (c : ℝ) {S A : Set ℝ} (hA : A ⊆ S) :
    SeparatedNhds (point c '' A) (point c '' (S \ A)) ↔
      IsGδ ((Subtype.val : S → ℝ) ⁻¹' A)ᶜ ∧ IsGδ ((Subtype.val : S → ℝ) ⁻¹' A) := by
  rw [separation_iff _ disjoint_sdiff_right]; have e : A ∪ (S \ A) = S := by grind
  rw [e, relativeFσ, relativeFσ]; have k : ((Subtype.val : S → ℝ) ⁻¹' (S \ A))ᶜ =
      (Subtype.val : S → ℝ) ⁻¹' A := by ext x; simp
  rw [k]

/-- **Two dense halves of a nonempty Baire support cannot be separated in the Sorgenfrey plane.**
Give a nonempty subset $S$ of the ordinary real line its Euclidean subspace topology and suppose
it is a Baire space. If $A$ and its complement in $S$ are both dense in $S$, their marked
antidiagonal images have no disjoint open neighborhoods in the Sorgenfrey plane.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problems 20.38.1–3, printed p. 111. -/
theorem baire_obstruction (c : ℝ) {S A : Set ℝ} [BaireSpace S] (hne : S.Nonempty) (hA : A ⊆ S)
    (ha : Dense ((Subtype.val : S → ℝ) ⁻¹' A)) (hb : Dense ((Subtype.val : S → ℝ) ⁻¹' A)ᶜ) :
    ¬ SeparatedNhds (point c '' A) (point c '' (S \ A)) := by
  intro h; have : Nonempty S := hne.to_subtype; obtain ⟨gb, ga⟩ := (dichotomy c hA).mp h
  obtain ⟨x, hx, k⟩ := (ha.inter_of_Gδ ga gb hb).nonempty; exact k hx

lemma no_uniform_width (c : ℝ) {A B : Set ℝ} (ha : A.Nonempty) (hb : Dense B)
    {r : ℝ} (hr : 0 < r) : ¬ Disjoint (tube c A (fun _ => r)) (tube c B (fun _ => r)) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.mp (hb x) r hr
  exact fun h => d.not_ge ((uniform_iff c A B r hr).mp h x hx y hy)

-- With the full label support, the subtype condition is just the ordinary condition on ℝ.
lemma full_partition (c : ℝ) (A : Set ℝ) : SeparatedNhds (point c '' A) (point c '' Aᶜ) ↔
    IsGδ A ∧ IsGδ Aᶜ := by
  have k := dichotomy c (subset_univ A)
  have trans (D : Set ℝ) : IsGδ ((Subtype.val : ↥(univ : Set ℝ) → ℝ) ⁻¹' D) ↔ IsGδ D := by
    constructor
    · intro h
      exact h.preimage (f := fun x : ℝ => (⟨x, trivial⟩ : ↥(univ : Set ℝ)))
        (continuous_id.subtype_mk _)
    · exact fun h => h.preimage continuous_subtype_val
  simpa only [← compl_eq_univ_sdiff, ← preimage_compl, trans, and_comm] using k

/-- **Separating all two-colorings is a property of the ordinary label subspace.**
Fix $S\subseteq\mathbb R$. Every partition of the marked copy of $S$ on one antidiagonal into
two sets admits disjoint open neighborhoods in the whole Sorgenfrey plane exactly when every
subset of $S$ is a countable union of relatively closed sets in the usual topology on $S$.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problems 20.38.1–3, printed p. 111. -/
theorem all_partitions (c : ℝ) (S : Set ℝ) :
    (∀ A ⊆ S, SeparatedNhds (point c '' A) (point c '' (S \ A))) ↔
      ∀ A ⊆ S, relativeFσ S A := by
  constructor
  · intro h A sub; have k := ((separation_iff c disjoint_sdiff_right).mp (h A sub)).1
    rwa [show A ∪ (S \ A) = S by grind] at k
  · intro h A sub; apply (separation_iff _ disjoint_sdiff_right).mpr
    rw [show A ∪ (S \ A) = S by grind]; exact ⟨h A sub, h _ sdiff_subset⟩

end Topology.SorgenfreyAntidiagonal
