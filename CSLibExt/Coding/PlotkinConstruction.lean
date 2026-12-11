/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
import Mathlib.Data.ENat.Lattice

/-!
# The Plotkin construction

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.19(2), p. 48. The exercise asks for the
finite-field parameters of the two-block code. Here length, dimension and minimum distance are
proved over arbitrary fields, including zero constituents with infinite minimum distance.
-/

@[expose] public section

namespace Cslib.CodingTheory.LinearCode

open Module
variable {F ι : Type*} [Field F] (C D : LinearCode F ι)

/-- **Two-block Plotkin encoder.** Let $C$ and $D$ be linear codes over a field $F$ with the
same coordinates. For input codewords $u\in C$ and $v\in D$, the first block is $u$ and the
second is $u+v$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.19(2), p. 48 for finite fields; the same
map is defined over any field. -/
def plotkinEncoder : (C × D) →ₗ[F] (ι ⊕ ι → F) where
  toFun p := Sum.elim (p.1 : ι → F) ((p.1 : ι → F) + p.2)
  map_add' p q := by ext (i | i) <;> simp [add_add_add_comm]
  map_smul' a p := by ext (i | i) <;> simp [mul_add]

/-- **Plotkin code.** For linear codes $C$ and $D$ over a field $F$ with the same coordinates,
the new code is the image of the linear map sending constituent words $u\in C$, $v\in D$ to
$(u,u+v)$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.19(2), p. 48 for finite fields; this definition
allows any field. -/
def plotkin : LinearCode F (ι ⊕ ι) := (plotkinEncoder C D).range

private theorem encoder_injective : Function.Injective (plotkinEncoder C D) := by
  intro p q h
  have hl (i : ι) : (p.1 : ι → F) i = q.1.val i := congrFun h (.inl i)
  have hr (i : ι) : (p.1 : ι → F) i + p.2.val i = q.1.val i + q.2.val i := congrFun h (.inr i)
  exact Prod.ext (Subtype.ext (funext hl)) (Subtype.ext (funext fun i ↦
    add_left_cancel (by simpa only [hl i] using hr i)))

/-- **Plotkin length and dimension.** For linear constituent codes over a field, of length $n$
and dimensions $k_1,k_2$, the two-block code has length $2n$ and dimension $k_1+k_2$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.19(2), p. 48 for the finite-field case;
the result holds over arbitrary fields here. -/
theorem plotkin_parameters [Fintype ι] : Fintype.card (ι ⊕ ι) = 2 * Fintype.card ι ∧
    finrank F (plotkin C D) = finrank F C + finrank F D := by
  exact ⟨by simp [two_mul], (LinearMap.finrank_range_of_inj (encoder_injective C D)).trans
    (Module.finrank_prod ..)⟩

private lemma weight_halves [Fintype ι] [DecidableEq F] (u v : ι → F) :
    hammingNorm (Sum.elim u v) = hammingNorm u + hammingNorm v := by
  classical
  unfold hammingNorm
  rw [← Finset.card_disjSum]
  congr 1; ext (i | i) <;> simp

/-- **Plotkin minimum distance.** For linear constituent codes over a field, of finite length,
with distances $d_1,d_2$, the two-block code has distance $\min(2d_1,d_2)$. A code with only the
zero word is assigned
distance $\infty$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.19(2), p. 48 for finite-field codes of finite distance.
The identity here also allows arbitrary fields and zero constituent codes. -/
theorem minDist_plotkin [Fintype ι] [DecidableEq F] :
    (plotkin C D).minDist = min (2 * C.minDist) D.minDist := by
  simp only [minDist_eq_minWeight]
  have hwt (u : C) (v : D) : hammingNorm (plotkinEncoder C D (u,v)) =
      hammingNorm u.val + hammingNorm (u.val + v.val) := weight_halves ..
  apply le_antisymm
  · apply le_min
    · simp only [minWeight, ENat.mul_iInf_of_ne (by decide : (2 : ℕ∞) ≠ 0), le_iInf_iff]
      intro u hu hn
      have hh : ((⟨u, hu⟩ : C), (0 : D)) ≠ 0 := fun h ↦ hn (congrArg (fun p : C × D ↦ p.1.val) h)
      have hw := minWeight_le (C := plotkin C D) ⟨_, rfl⟩
        ((map_ne_zero_iff _ (encoder_injective C D)).mpr hh)
      change (plotkin C D).minWeight ≤ 2 * (hammingNorm u : ℕ∞)
      simpa [hwt, two_mul] using hw
    · apply le_minWeight_iff.mpr
      intro v hv hn
      have hh : ((0 : C), (⟨v, hv⟩ : D)) ≠ 0 := fun h ↦ hn (congrArg (fun p : C × D ↦ p.2.val) h)
      have hw := minWeight_le (C := plotkin C D) ⟨_, rfl⟩
        ((map_ne_zero_iff _ (encoder_injective C D)).mpr hh)
      simpa [hwt] using hw
  · apply le_minWeight_iff.mpr
    rintro _ ⟨⟨u,v⟩, rfl⟩ hn
    rw [hwt]
    by_cases hv : v.val = 0
    · have hu : u.val ≠ 0 := by
        intro h; apply hn; ext (i | i) <;> simp [plotkinEncoder, h, hv]
      simpa [hv, two_mul] using (min_le_left (2 * C.minWeight) D.minWeight).trans
        (mul_le_mul_of_nonneg_left (minWeight_le u.property hu) (by decide : 0 ≤ (2 : ℕ∞)))
    · have h := hammingNorm_sub_le (u.val + v.val) u.val
      rw [add_sub_cancel_left, add_comm] at h
      exact (min_le_right _ _).trans ((minWeight_le v.property hv).trans (by exact_mod_cast h))

end Cslib.CodingTheory.LinearCode
