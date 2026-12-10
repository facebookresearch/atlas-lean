/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ToricCode

/-!
# Toric code check operators commute

`Cslib.CodingTheory.toricCode_checks_commute` proves commutation and the two
ordered product identities for the toric code with `2 ≤ L`.

## Main results

- `Cslib.CodingTheory.toricCode_checks_commute`.

## References

- A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*,
  Annals of Physics 303 (2003), 2–30, Section 2 of the published article
  (Section 1 of the arXiv version), paragraphs after equations (1) and (2).
- E. Dennis, A. Kitaev, A. Landahl and J. Preskill, *Topological quantum memory*,
  Journal of Mathematical Physics 43 (2002), 4452–4505, Section III.A.
-/

namespace Cslib.CodingTheory

open scoped Matrix
open ToricCode

private theorem checks_dot_zero (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (x y u v : ZMod L) :
    (vertexCheck x y).x ⬝ᵥ (faceCheck u v).z = 0 := by
  let _ : Fact (1 < L) := ⟨by omega⟩
  have hx : x ≠ x - 1 := fun h ↦ one_ne_zero (sub_eq_self.mp h.symm)
  have hy : y ≠ y - 1 := fun h ↦ one_ne_zero (sub_eq_self.mp h.symm)
  rw [dotProduct, ← (edgeEquiv L).sum_comp]
  simp only [vertexCheck_x_edge, faceCheck_z_edge, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem_eq]
  simp only [ToricCode.star]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp only [mem_plaquette_iff, Prod.mk.injEq, Bool.false_eq_true,
      Bool.true_eq_false, and_false, and_true, or_false, false_or,
      sub_eq_iff_eq_add]
    by_cases hxu : x = u <;> by_cases hxup : x = u + 1 <;>
      by_cases hyv : y = v <;> by_cases hyvp : y = v + 1 <;>
      simp_all [CharTwo.add_self_eq_zero]
  all_goals simp [hx, hy]

private theorem star_sum_zero (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (e : Edge L) :
    (∑ s : ZMod L × ZMod L, if e ∈ ToricCode.star s.1 s.2 then 1 else 0 : ZMod 2) = 0 := by
  let _ : Fact (1 < L) := ⟨by omega⟩
  rcases e with ⟨⟨a, b⟩, d⟩
  cases d
  · have hm : ∀ s : ZMod L × ZMod L,
        ((a, b), false) ∈ ToricCode.star s.1 s.2 ↔
          s ∈ ({(a, b), (a + 1, b)} : Finset (ZMod L × ZMod L)) := by
      rintro ⟨x, y⟩
      simp [mem_star_iff, eq_sub_iff_add_eq, eq_comm]
    simp_rw [hm]
    rw [Finset.sum_ite_mem_eq]
    simp [CharTwo.two_eq_zero]
  · have hm : ∀ s : ZMod L × ZMod L,
        ((a, b), true) ∈ ToricCode.star s.1 s.2 ↔
          s ∈ ({(a, b), (a, b + 1)} : Finset (ZMod L × ZMod L)) := by
      rintro ⟨x, y⟩
      simp [mem_star_iff, eq_sub_iff_add_eq, eq_comm]
    simp_rw [hm]
    rw [Finset.sum_ite_mem_eq]
    simp [CharTwo.two_eq_zero]

private theorem plaquette_sum_zero (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (e : Edge L) :
    (∑ s : ZMod L × ZMod L, if e ∈ plaquette s.1 s.2 then 1 else 0 : ZMod 2) = 0 := by
  let _ : Fact (1 < L) := ⟨by omega⟩
  rcases e with ⟨⟨a, b⟩, d⟩
  cases d
  · have hm : ∀ s : ZMod L × ZMod L,
        ((a, b), false) ∈ plaquette s.1 s.2 ↔
          s ∈ ({(a, b), (a, b - 1)} : Finset (ZMod L × ZMod L)) := by
      rintro ⟨x, y⟩
      simp [mem_plaquette_iff, eq_sub_iff_add_eq, eq_comm]
    simp_rw [hm]
    rw [Finset.sum_ite_mem_eq]
    have hb : b ≠ b - 1 := fun h ↦ one_ne_zero (sub_eq_self.mp h.symm)
    simp [hb, CharTwo.two_eq_zero]
  · have hm : ∀ s : ZMod L × ZMod L,
        ((a, b), true) ∈ plaquette s.1 s.2 ↔
          s ∈ ({(a, b), (a - 1, b)} : Finset (ZMod L × ZMod L)) := by
      rintro ⟨x, y⟩
      simp [mem_plaquette_iff, eq_sub_iff_add_eq, eq_comm]
    simp_rw [hm]
    rw [Finset.sum_ite_mem_eq]
    have ha : a ≠ a - 1 := fun h ↦ one_ne_zero (sub_eq_self.mp h.symm)
    simp [ha, CharTwo.two_eq_zero]

private theorem pure_x_prod (n : ℕ) (l : List (Fin n → ZMod 2)) :
    (l.map (fun a ↦ (⟨0, a, 0⟩ : PauliGroup n))).prod = ⟨0, l.sum, 0⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih]
    apply PauliGroup.ext
    · change 0 + 0 + 2 * ((0 ⬝ᵥ l.sum).val : ZMod 4) = 0
      simp
    · rfl
    · change (0 : Fin n → ZMod 2) + 0 = 0
      simp

private theorem pure_z_prod (n : ℕ) (l : List (Fin n → ZMod 2)) :
    (l.map (fun a ↦ (⟨0, 0, a⟩ : PauliGroup n))).prod = ⟨0, 0, l.sum⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih]
    apply PauliGroup.ext
    · change 0 + 0 + 2 * ((a ⬝ᵥ 0).val : ZMod 4) = 0
      simp
    · change (0 : Fin n → ZMod 2) + 0 = 0
      simp
    · rfl

private theorem vertex_product_one (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    ((Finset.univ : Finset (ZMod L × ZMod L)).toList.map
      (fun s ↦ vertexCheck s.1 s.2)).prod = 1 := by
  have hsum : ((Finset.univ : Finset (ZMod L × ZMod L)).toList.map
      (fun s ↦ (vertexCheck s.1 s.2).x)).sum = 0 := by
    rw [Finset.sum_map_toList]
    funext i
    rw [Finset.sum_apply]
    simpa only [vertexCheck, PauliGroup.x, Pi.zero_apply] using
      star_sum_zero L hL ((edgeEquiv L).symm i)
  have hp := pure_x_prod (2 * L ^ 2)
    ((Finset.univ : Finset (ZMod L × ZMod L)).toList.map
      (fun s ↦ (vertexCheck s.1 s.2).x))
  rw [hsum] at hp
  change _ = (⟨0, 0, 0⟩ : PauliGroup (2 * L ^ 2))
  simpa only [List.map_map, Function.comp_def, vertexCheck] using hp

private theorem face_product_one (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    ((Finset.univ : Finset (ZMod L × ZMod L)).toList.map
      (fun s ↦ faceCheck s.1 s.2)).prod = 1 := by
  have hsum : ((Finset.univ : Finset (ZMod L × ZMod L)).toList.map
      (fun s ↦ (faceCheck s.1 s.2).z)).sum = 0 := by
    rw [Finset.sum_map_toList]
    funext i
    rw [Finset.sum_apply]
    simpa only [faceCheck, PauliGroup.z, Pi.zero_apply] using
      plaquette_sum_zero L hL ((edgeEquiv L).symm i)
  have hp := pure_z_prod (2 * L ^ 2)
    ((Finset.univ : Finset (ZMod L × ZMod L)).toList.map
      (fun s ↦ (faceCheck s.1 s.2).z))
  rw [hsum] at hp
  change _ = (⟨0, 0, 0⟩ : PauliGroup (2 * L ^ 2))
  simpa only [List.map_map, Function.comp_def, faceCheck] using hp

private noncomputable def pauliMatrixHom (n : ℕ) :
    PauliGroup n →* Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ where
  toFun := PauliGroup.toMatrix
  map_one' := PauliGroup.toMatrix_one
  map_mul' := PauliGroup.toMatrix_mul

/-- **Toric code check operators commute.** For `2 ≤ L`, every vertex operator
`A_s` commutes with every face operator `B_p`, vertex operators commute among
themselves, face operators commute among themselves, and the products over all
`s` and over all `p` are `I`. Vertices and faces are indexed by
`ZMod L × ZMod L`; the products are over `Finset.univ.toList` order and are
well-defined since the factors commute.

Sources: A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*,
Annals of Physics 303 (2003), 2–30, Section 2 of the published article
(Section 1 of the arXiv version), paragraphs after equations (1) and (2);
E. Dennis, A. Kitaev, A. Landahl and J. Preskill, *Topological quantum memory*,
Journal of Mathematical Physics 43 (2002), 4452–4505, Section III.A. -/
public theorem toricCode_checks_commute (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    (∀ x₁ y₁ x₂ y₂ : ZMod L,
      Commute (ToricCode.vertexCheck x₁ y₁).toMatrix
        (ToricCode.faceCheck x₂ y₂).toMatrix)
    ∧ (∀ x₁ y₁ x₂ y₂ : ZMod L,
      Commute (ToricCode.vertexCheck x₁ y₁).toMatrix
        (ToricCode.vertexCheck x₂ y₂).toMatrix)
    ∧ (∀ x₁ y₁ x₂ y₂ : ZMod L,
      Commute (ToricCode.faceCheck x₁ y₁).toMatrix
        (ToricCode.faceCheck x₂ y₂).toMatrix)
    ∧ ((Finset.univ : Finset (ZMod L × ZMod L)).toList.map
        (fun s => (ToricCode.vertexCheck s.1 s.2).toMatrix)).prod = 1
    ∧ ((Finset.univ : Finset (ZMod L × ZMod L)).toList.map
        (fun p => (ToricCode.faceCheck p.1 p.2).toMatrix)).prod = 1
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ y₁ x₂ y₂
    rw [PauliGroup.commute_toMatrix_iff, PauliGroup.symplecticForm_apply]
    simpa [PauliGroup.vec, vertexCheck, faceCheck] using
      checks_dot_zero L hL x₁ y₁ x₂ y₂
  · intro x₁ y₁ x₂ y₂
    rw [PauliGroup.commute_toMatrix_iff, PauliGroup.symplecticForm_apply]
    simp [PauliGroup.vec, vertexCheck]
  · intro x₁ y₁ x₂ y₂
    rw [PauliGroup.commute_toMatrix_iff, PauliGroup.symplecticForm_apply]
    simp [PauliGroup.vec, faceCheck]
  · have h := (pauliMatrixHom (2 * L ^ 2)).map_list_prod
      ((Finset.univ : Finset (ZMod L × ZMod L)).toList.map
        (fun s ↦ vertexCheck s.1 s.2))
    rw [vertex_product_one L hL, map_one] at h
    simpa [List.map_map, Function.comp_def, pauliMatrixHom] using h.symm
  · have h := (pauliMatrixHom (2 * L ^ 2)).map_list_prod
      ((Finset.univ : Finset (ZMod L × ZMod L)).toList.map
        (fun s ↦ faceCheck s.1 s.2))
    rw [face_product_one L hL, map_one] at h
    simpa [List.map_map, Function.comp_def, pauliMatrixHom] using h.symm


end Cslib.CodingTheory
