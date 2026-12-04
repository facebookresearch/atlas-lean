/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Actual words of simplex degeneracies

Every epimorphism of finite ordinals is a composite of the original
simplex degeneracies. The word retains its source and target degrees,
including degree zero, and its interpretation is the supplied ordinal
map itself. No choice of a different latching arrow is made.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped Simplicial

namespace SimplexCategory

/-- A word of the actual degeneracies, with the full source and target degrees. -/
inductive EpiDegeneracyWord : ℕ → ℕ → Type
  | nil (n : ℕ) : EpiDegeneracyWord n n
  | cons {n k : ℕ} (i : Fin (n + 1)) (tail : EpiDegeneracyWord n k) :
      EpiDegeneracyWord (n + 1) k

namespace EpiDegeneracyWord

/-- Interpret a word using the original `SimplexCategory.σ` maps. -/
def toSimplex : {n k : ℕ} → EpiDegeneracyWord n k → (⦋n⦌ ⟶ ⦋k⦌)
  | _, _, .nil n => 𝟙 ⦋n⦌
  | _, _, .cons i tail => σ i ≫ toSimplex tail

/-- Every interpreted word is genuinely epi. -/
instance toSimplex_epi {n k : ℕ} (w : EpiDegeneracyWord n k) : Epi w.toSimplex := by
  induction w with
  | nil n => change Epi (𝟙 ⦋n⦌); infer_instance
  | cons i tail ih =>
      let _ : Epi tail.toSimplex := ih
      change Epi (σ i ≫ tail.toSimplex)
      infer_instance

/-- Concatenate two words without changing any of their original positions. -/
def comp : {n k l : ℕ} → EpiDegeneracyWord n k → EpiDegeneracyWord k l →
    EpiDegeneracyWord n l
  | _, _, _, .nil _, v => v
  | _, _, _, .cons i tail, v => .cons i (comp tail v)

/-- Word concatenation is composition of the actual ordinal maps. -/
theorem toSimplex_comp {n k l : ℕ} (w : EpiDegeneracyWord n k)
    (v : EpiDegeneracyWord k l) :
    (w.comp v).toSimplex = w.toSimplex ≫ v.toSimplex := by
  induction w with
  | nil n => exact (Category.id_comp _).symm
  | cons i tail ih =>
      change σ i ≫ (tail.comp v).toSimplex = (σ i ≫ tail.toSimplex) ≫ v.toSimplex
      rw [ih, Category.assoc]

/-- The actual ordinal epi has a degeneracy word. The proof uses the original
noninjective-map factorization and decreases its source degree at each step. -/
theorem exists_word {n k : ℕ} (θ : ⦋n⦌ ⟶ ⦋k⦌) [Epi θ] :
    ∃ w : EpiDegeneracyWord n k, w.toSimplex = θ := by
  induction n generalizing k with
  | zero =>
      have hk : k = 0 := Nat.eq_zero_of_le_zero (le_of_epi θ)
      subst k
      exact ⟨.nil 0, (eq_id_of_epi θ).symm⟩
  | succ n ih =>
      by_cases hk : k = n + 1
      · subst k
        exact ⟨.nil (n + 1), (eq_id_of_epi θ).symm⟩
      · have hnot : ¬Function.Injective θ.toOrderHom := by
          intro h
          let _ : Mono θ := (mono_iff_injective (f := θ)).mpr h
          exact hk (le_antisymm (le_of_epi θ) (le_of_mono θ))
        obtain ⟨i, θ', hθ⟩ := eq_σ_comp_of_not_injective θ hnot
        let _ : Epi (σ i ≫ θ') := by rw [← hθ]; infer_instance
        let _ : Epi θ' := epi_of_epi (σ i) θ'
        obtain ⟨w, hw⟩ := ih θ'
        exact ⟨.cons i w, (congrArg (fun f => σ i ≫ f) hw).trans hθ.symm⟩

/-- Choose a word for the supplied epi; the interpretation theorem preserves
that epi exactly, rather than only its cuts or its isomorphism class. -/
def ofEpi {n k : ℕ} (θ : ⦋n⦌ ⟶ ⦋k⦌) [Epi θ] : EpiDegeneracyWord n k :=
  Classical.choose (exists_word θ)

/-- The chosen word represents the original epi, including empty target degree. -/
theorem toSimplex_ofEpi {n k : ℕ} (θ : ⦋n⦌ ⟶ ⦋k⦌) [Epi θ] :
    (ofEpi θ).toSimplex = θ := Classical.choose_spec (exists_word θ)

end EpiDegeneracyWord
end SimplexCategory
