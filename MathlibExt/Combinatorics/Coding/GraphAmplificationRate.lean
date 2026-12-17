/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Rate of graph amplification

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.5, Definition 11.5.1 and Lemma 11.5.2, p. 219.
-/

public section

namespace MathlibExt.Combinatorics.Coding.GraphAmplificationRate

open Finset Real

/-- **Rate of graph amplification.** Let the finite input alphabet have at least two symbols. Form
$m>0$ ordered blocks, reading $d>0$ input symbols at each right vertex. If every input position
occurs exactly $c>0$ times among the blocks, the image code has the same number of words as the
input code, and its rate in the block alphabet equals the input rate divided by $c$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.5, Definition 11.5.1 and Lemma 11.5.2, p. 219, which state the
rate $R(C)/c$ for binary linear codes on biregular graphs. The version for any code over a
finite alphabet is proved here. -/
theorem card_and_rate_of_regular_blocks {n m d c : ℕ} (hc : 0 < c) (hd : 0 < d) (hm : 0 < m)
    {A : Type*} [Fintype A] [DecidableEq A] (hq : 2 ≤ Fintype.card A)
    (neighbor : Fin m → Fin d → Fin n)
    (regular : ∀ i, #{e : Fin m × Fin d | neighbor e.1 e.2 = i} = c)
    (C : Finset (Fin n → A)) :
    let C' := C.image (fun x v j ↦ x (neighbor v j))
    C'.card = C.card ∧
      logb (Fintype.card (Fin d → A)) C'.card / m = (logb (Fintype.card A) C.card / n) / c := by
  classical
  intro C'
  let read (x : Fin n → A) v j := x (neighbor v j)
  have hsurj (i : Fin n) : ∃ v j, neighbor v j = i := by
    have hex : (univ.filter fun e : Fin m × Fin d ↦ neighbor e.1 e.2 = i).Nonempty :=
      card_pos.mp ((regular i).symm ▸ hc)
    obtain ⟨⟨v, j⟩, he⟩ := hex
    exact ⟨v, j, (mem_filter.mp he).2⟩
  have hinj : Function.Injective read := by
    intro x y h
    funext i
    obtain ⟨v, j, rfl⟩ := hsurj i
    exact congrFun (congrFun h v) j
  have hcard : C'.card = C.card := card_image_of_injective C hinj
  have edges : m * d = n * c := by
    have he := card_eq_sum_card_fiberwise (f := fun e : Fin m × Fin d ↦ neighbor e.1 e.2)
      (s := univ) (t := univ) (fun _ _ ↦ mem_univ _)
    simpa [regular] using he
  refine ⟨hcard, ?_⟩
  rw [hcard, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, logb, logb, log_pow]
  have he : (m : ℝ) * d = n * c := by exact_mod_cast edges
  have hn : n ≠ 0 := by
    intro h
    rw [h, zero_mul] at edges
    exact (Nat.mul_ne_zero hm.ne' hd.ne') edges
  have hl : 0 < log (Fintype.card A : ℝ) :=
    log_pos (by exact_mod_cast (show 1 < Fintype.card A by omega))
  field_simp [Nat.cast_ne_zero.mpr hn, hl.ne']
  nlinarith [congrArg (fun z : ℝ ↦ log C.card * log (Fintype.card A) * z) he]

end MathlibExt.Combinatorics.Coding.GraphAmplificationRate
