/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Inversion of conditional endpoint-parity readings on all count prefixes.**
For each $k\ge0$ sample a count from $0,\ldots,k+1$ in proportion to fixed positive
weights. Report only the chance $q_k$ that the sample has the parity of $k+1$.
Interior reports come from positive weights exactly when $q_k+q_{k+1}>1$ for every
$k$. Fixing the scale by $w_0=1$ makes the weights unique. The parity mass at index
$j$ is the product of the first $j$ reported odds; an atom from index two onwards
is the difference of its parity mass and the parity mass two indices earlier.
Each sampling experiment is finite; no normalization of the entire sequence is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, describes sampling on count layers. The
inverse and feasibility criterion from conditional parity readings of count prefixes are proved
here. -/
theorem prefix_parity_weight_inverse (q : ℕ → ℝ) (hq : ∀ k, q k ∈ Set.Ioo 0 1) :
    let H := fun k => ∏ j∈range k,q j/(1-q j)
    let w : ℕ → ℝ := fun k => match k with
      | 0 => 1
      | 1 => H 1
      | j+2 => H (j+2)-H j
    let paritySum := fun f : ℕ → ℝ => Nat.twoStepInduction (motive := fun _ => ℝ)
      (f 0) (f 1) (fun k u _ => f (k+2)+u)
    let fit := fun f : ℕ → ℝ => f 0=1 ∧ (∀ i,0<f i) ∧
      ∀ k,paritySum f (k+1)/(paritySum f k+paritySum f (k+1))=q k
    ((∃ f,fit f) ↔ ∀ k,1<q k+q (k+1)) ∧
      ((∀ k,1<q k+q (k+1)) → fit w) ∧ ∀ f,fit f → f=w := by
  intro H w paritySum fit
  have d k : 0<1-q k := sub_pos.mpr (hq k).2
  have hpos k : 0<H k := prod_pos (fun j _ => div_pos (hq j).1 (d j))
  have step k : H (k+1)=H k*(q k/(1-q k)) := prod_range_succ ..
  have two k : 0<w (k+2) ↔ 1<q k+q (k+1) := by
    change 0<H (k+2)-H k ↔ _; rw [step (k+1),step k,mul_assoc,sub_pos]
    rw [lt_mul_iff_one_lt_right (hpos k),div_mul_div_comm,lt_div_iff₀ (mul_pos (d _) (d _))]
    constructor <;> intro h <;> nlinarith only [h]
  have sumw k : paritySum w k=H k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _|(_|k)
      · simp [paritySum,Nat.twoStepInduction,w,H]
      · rfl
      · change (H (k+2)-H k)+paritySum w k=H (k+2); rw [ih k (by omega)]; ring
  have gen (ok : ∀ k,1<q k+q (k+1)) : fit w := by
    refine ⟨rfl,?_,?_⟩
    · intro k; rcases k with _|(_|k)
      · exact zero_lt_one
      · exact hpos 1
      · exact (two k).mpr (ok k)
    · intro k; rw [sumw,sumw]; apply (div_eq_iff (add_pos (hpos _) (hpos _)).ne').mpr
      rw [step]; field_simp [(d k).ne']; ring
  have unique f (ok : fit f) : f=w := by
    have pos k : 0<paritySum f k := by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        rcases k with _|(_|k)
        · exact ok.2.1 _
        · exact ok.2.1 _
        · exact add_pos (ok.2.1 _) (ih k (by omega))
    have known k : paritySum f k=H k := by
      induction k with
      | zero => simpa [paritySum,Nat.twoStepInduction,H] using ok.1
      | succ k ih =>
        have eq := (div_eq_iff (add_pos (pos _) (pos _)).ne').mp (ok.2.2 k)
        rw [step,←ih,←mul_div_assoc]; apply (eq_div_iff (d _).ne').mpr; linarith only [eq]
    funext k; rcases k with _|(_|k)
    · exact ok.1
    · exact known 1
    · have eq := known (k+2); change f (k+2)+paritySum f k=H (k+2) at eq
      rw [known] at eq; change f (k+2)=H (k+2)-H k; linarith only [eq]
  exact ⟨⟨fun ⟨f,ok⟩ k => (two k).mp (unique f ok ▸ ok.2.1 _),fun ok => ⟨w,gen ok⟩⟩,gen,unique⟩

end MathlibExt.Probability
