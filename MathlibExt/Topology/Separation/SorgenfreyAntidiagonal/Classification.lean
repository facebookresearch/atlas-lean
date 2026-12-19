/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Separation.SorgenfreyAntidiagonal.Covers
import Mathlib.Tactic

/-!
# The relative F-sigma criterion
-/

public noncomputable section
open Set Counterexample.SorgenfreyLine
open scoped SorgenfreyLine
namespace Topology.SorgenfreyAntidiagonal

-- F-sigma in the indicated subspace, expressed with the native G-delta predicate on its complement.
@[expose]
def relativeFσ {X : Type*} [TopologicalSpace X] (S A : Set X) : Prop :=
  IsGδ ((Subtype.val : S → X) ⁻¹' A)ᶜ

lemma relative_iff {X : Type*} [TopologicalSpace X] (S A : Set X) : relativeFσ S A ↔
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ S ∩ A = S ∩ ⋃ n, F n := by
  constructor
  · intro h; obtain ⟨U, ho, eq⟩ := h.eq_iInter_nat
    choose F hc hF using fun n => isClosed_induced_iff.mp (ho n).isClosed_compl
    refine ⟨F, hc, ?_⟩; ext x; by_cases hx : x ∈ S; swap; · simp [hx]
    have e := Set.ext_iff.mp eq (⟨x, hx⟩ : S)
    have h1 (n) := Set.ext_iff.mp (hF n) (⟨x, hx⟩ : S)
    simp only [mem_compl_iff, mem_preimage, mem_iInter] at e h1
    simp only [mem_inter_iff, hx, true_and, mem_iUnion]
    simpa only [h1, not_not, not_forall] using not_congr e
  · rintro ⟨F, hF, eq⟩
    apply isGδ_iff_eq_iInter_nat.mpr
    refine ⟨fun n => ((Subtype.val : S → X) ⁻¹' F n)ᶜ,
      fun n => ((hF n).preimage continuous_subtype_val).isOpen_compl, ?_⟩
    ext ⟨x, hx⟩; have e := Set.ext_iff.mp eq x
    simp only [mem_inter_iff, hx, true_and, mem_iUnion] at e
    simpa only [mem_preimage, mem_compl_iff, mem_iInter, not_exists] using not_congr e

lemma split_layers {X : Type*} [TopologicalSpace X] {A B : Set X} (dis : Disjoint A B) :
    relativeFσ (A ∪ B) A ↔
      ∃ F : ℕ → Set X, A ⊆ ⋃ n, F n ∧ ∀ n, IsClosed (F n) ∧ Disjoint (F n) B := by
  rw [relative_iff]; constructor
  · rintro ⟨F, hF, e⟩; refine ⟨F, fun x hx => ?_, fun n => ⟨hF n, ?_⟩⟩
    · exact (e ▸ (show x ∈ (A ∪ B) ∩ A from ⟨Or.inl hx, hx⟩)).2
    · apply disjoint_left.mpr; intro x hx hb
      have h : x ∈ (A ∪ B) ∩ ⋃ n, F n := ⟨Or.inr hb, mem_iUnion.mpr ⟨n, hx⟩⟩
      rw [← e] at h; exact disjoint_left.mp dis h.2 hb
  · rintro ⟨F, cov, hF⟩; refine ⟨F, fun n => (hF n).1, ?_⟩; ext x; constructor
    · rintro ⟨hx, ha⟩; exact ⟨hx, cov ha⟩
    · rintro ⟨hx, h⟩; refine ⟨hx, ?_⟩; rcases hx with ha | hb; · exact ha
      obtain ⟨n, hn⟩ := mem_iUnion.mp h; exact (disjoint_left.mp (hF n).2 hn hb).elim

/-- **Antidiagonal sets have disjoint plane neighborhoods exactly for relative F-sigma pairs.**
Let $A,B$ be disjoint subsets of $\mathbb R$ and fix $c\in\mathbb R$. The two sets of points
$(x,c-x)$ labeled by $A$ and $B$ have disjoint open neighborhoods in the whole Sorgenfrey plane
if and only if both $A$ and $B$ are countable unions of closed sets in $A\cup B$, with its
ordinary Euclidean subspace topology. No closedness of $A\cup B$ in the real line is required.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, Problems 20.38.1–3, printed p. 111. The exercises do not state this classification. -/
theorem separation_iff (c : ℝ) {A B : Set ℝ} (dis : Disjoint A B) :
    SeparatedNhds (point c '' A) (point c '' B) ↔ relativeFσ (A ∪ B) A ∧ relativeFσ (A ∪ B) B := by
  rw [← hasSeparatingCovers_iff_separatedNhds, cover_iff, cover_iff, ← split_layers dis,
    ← split_layers dis.symm,
    union_comm B A]

end Topology.SorgenfreyAntidiagonal
