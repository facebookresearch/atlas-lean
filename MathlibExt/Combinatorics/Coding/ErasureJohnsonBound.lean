/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.PlotkinBound
import Mathlib.Tactic

/-!
# A list bound after erasing coordinates

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.17, p. 157, with Exercise 7.14, p. 155, and
Theorem 4.4.1(2).
-/

@[expose] public section
namespace MathlibExt.Combinatorics.Coding.ErasureJohnson

open Finset

variable {A : Type*} [DecidableEq A] {n d : ℕ}

/-- **Completion list for a partial word.** Fix a finite code $C$ of length $n$ over an
alphabet with decidable equality, a set $E$ of erased positions and a word $y$. Keep exactly
the codewords agreeing with $y$ on the complement of $E$; the entries of $y$ on $E$ do not
affect this list.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercises 7.14 and 7.17, pp. 155, 157. -/
def completions (C : Finset (Fin n → A)) (E : Finset (Fin n)) (y : Fin n → A) :=
  C.filter fun w ↦ ∀ j, j ∉ E → w j = y j

private lemma dist_restrict (E : Finset (Fin n)) (w v : Fin n → A)
    (h : ∀ j, j ∉ E → w j = v j) : hammingDist w v =
      hammingDist (fun j ↦ w (E.equivFin.symm j).val) (fun j ↦ v (E.equivFin.symm j).val) := by
  classical
  unfold hammingDist
  apply card_bij (fun j hj ↦ E.equivFin ⟨j, by
    by_contra hn; exact (mem_filter.mp hj).2 (h j hn)⟩)
  · intro j hj; simpa using (mem_filter.mp hj).2
  · intro a ha b hb he; exact congrArg Subtype.val (E.equivFin.injective he)
  · intro j hj
    refine ⟨(E.equivFin.symm j).val, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, ?_⟩
    exact E.equivFin.apply_symm_apply j

/-- **Integer erasure list bound.** Let $C$ be a finite code of length $n$ over a finite
alphabet of size $q$ with decidable equality. Suppose different words differ in at least $d$
positions. Fix $s$ erased positions and any symbol assignment on the rest. Write
$a=\max\{q-1,0\}$. If $as<qd$, the number $M$ of compatible codewords satisfies
$M\max\{qd-as,0\}\le qd$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.17, p. 157, asks for the relative erasure-list
bound and suggests the Plotkin bound (Theorem 4.4.1(2)). Here applying it to compatible words
on the erased positions yields the integer inequality with gap $qd-(q-1)s$. -/
theorem card_mul_gap_le [Fintype A] (C : Finset (Fin n → A)) (E : Finset (Fin n)) (y : Fin n → A)
    (hdist : ∀ w ∈ C, ∀ v ∈ C, w ≠ v → d ≤ hammingDist w v)
    (hgap : (Fintype.card A - 1) * E.card < Fintype.card A * d) :
    (completions C E y).card * (Fintype.card A * d - (Fintype.card A - 1) * E.card) ≤
      Fintype.card A * d := by
  classical
  let S := completions C E y
  let f (w : Fin n → A) (j : Fin E.card) := w (E.equivFin.symm j).val
  have hd (w v : Fin n → A) (hw : w ∈ S) (hv : v ∈ S) : hammingDist w v = hammingDist (f w) (f v) :=
    dist_restrict E w v (fun j hj ↦
      ((mem_filter.mp hw).2 j hj).trans ((mem_filter.mp hv).2 j hj).symm)
  have hinj : Set.InjOn f (↑S : Set (Fin n → A)) := fun w hw v hv he ↦ hammingDist_eq_zero.mp
    ((hd w v hw hv).trans (he ▸ hammingDist_self _))
  have hsep : ∀ a ∈ S.image f, ∀ b ∈ S.image f, a ≠ b → d ≤ hammingDist a b := by
    rintro _ ha _ hb hab
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    rw [← hd _ _ hw hv]
    exact hdist w (mem_filter.mp hw).1 v (mem_filter.mp hv).1 (fun h ↦ hab (congrArg f h))
  simpa only [card_image_of_injOn hinj] using PlotkinBound.card_mul_le (S.image f) hsep hgap

/-- **Johnson-type radius for erasure lists.** Fix a finite alphabet of $q\ge2$ letters with
 decidable equality and a finite code of length $n$ whose distinct words are separated by
 at least $d>0$ Hamming positions. For a real $g>0$, erase at most $(q/(q-1)-g)d$ symbols.
 Every assignment outside those positions extends to at most $q/((q-1)g)$ codewords.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.17, p. 157 (erasure radius in symbols). -/
theorem card_le_of_erased_le [Fintype A] (C : Finset (Fin n → A)) (E : Finset (Fin n))
    (y : Fin n → A) (hq : 2 ≤ Fintype.card A) (hd : 0 < d) {g : ℝ} (hg : 0 < g)
    (hdist : ∀ w ∈ C, ∀ v ∈ C, w ≠ v → d ≤ hammingDist w v)
    (he : (E.card : ℝ) ≤ (((Fintype.card A : ℝ) / (Fintype.card A - 1) - g) * d)) :
    ((completions C E y).card : ℝ) ≤ Fintype.card A / (((Fintype.card A : ℝ) - 1) * g) := by
  let q : ℝ := Fintype.card A
  have hq' : (1 : ℝ) < q := by dsimp [q]; exact_mod_cast (show 1 < Fintype.card A by omega)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq1 := sub_pos.mpr hq'
  have hden := mul_pos hq1 hg
  have hscale : (q - 1) * E.card ≤ (q - (q - 1) * g) * d := by
    have hx := mul_le_mul_of_nonneg_left he hq1.le
    dsimp [q] at *; field_simp at hx ⊢; nlinarith
  have hgapR : (q - 1) * E.card < q * d := by nlinarith [mul_pos hden hd']
  have hqm : ((Fintype.card A - 1 : ℕ) : ℝ) = q - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hgap : (Fintype.card A - 1) * E.card < Fintype.card A * d := by
    rw [← hqm] at hgapR
    dsimp only [q] at hgapR
    exact_mod_cast hgapR
  have h := card_mul_gap_le C E y hdist hgap
  have h' : ((completions C E y).card : ℝ) * (q * d - (q - 1) * E.card) ≤ q * d := by
    rw [← hqm, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_sub hgap.le]; exact_mod_cast h
  apply (le_div_iff₀ hden).mpr
  apply le_of_mul_le_mul_right (a := (d : ℝ)) _ hd'
  calc
    ((completions C E y).card : ℝ) * ((q - 1) * g) * d ≤
        (completions C E y).card * (q * d - (q - 1) * E.card) := by
          rw [mul_assoc]; gcongr; linarith
    _ ≤ _ := h'

end MathlibExt.Combinatorics.Coding.ErasureJohnson
