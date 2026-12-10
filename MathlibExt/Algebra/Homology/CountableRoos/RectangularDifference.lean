/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.CountableRoos.FiniteStages

/-!
# The actual rectangular finite difference matrix

The finite full-tail quotient has one more source than target coordinate.
Its difference matrix is surjective for every original endomorphism: the
last source coordinate may be prescribed and every other coordinate is
then obtained by finite backward substitution.
-/

@[expose] public noncomputable section

universe u v

namespace LinearMap.CountableRoos

variable {k : Type u} [CommRing k]
  {V : Type v} [AddCommGroup V] [Module k V]

def rectangularDifference (ρ : V →ₗ[k] V) (n : ℕ) :
    (Fin (n + 1) → V) →ₗ[k] Fin n → V :=
  LinearMap.pi (fun i => LinearMap.proj i.castSucc - ρ.comp (LinearMap.proj i.succ))

@[simp]
theorem rectangularDifference_apply (ρ : V →ₗ[k] V) (n : ℕ)
    (a : Fin (n + 1) → V) (i : Fin n) :
    rectangularDifference ρ n a i = a i.castSucc - ρ (a i.succ) := rfl

theorem rectangularDifference_lift (ρ : V →ₗ[k] V) (n : ℕ)
    (b : Fin n → V) (x : V) :
    ∃ a : Fin (n + 1) → V, rectangularDifference ρ n a = b ∧ a (Fin.last n) = x := by
  induction n generalizing b x with
  | zero =>
      refine ⟨fun _ => x, ?_, rfl⟩
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      let y := b (Fin.last n) + ρ x
      obtain ⟨a, ha, hlast⟩ := ih (fun i => b i.castSucc) y
      refine ⟨Fin.snoc a x, ?_, Fin.snoc_last⟩
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change Fin.snoc a x (Fin.last n).castSucc -
          ρ (Fin.snoc a x (Fin.last n).succ) = b (Fin.last n)
        rw [Fin.snoc_castSucc, Fin.snoc_last, hlast]
        simp [y]
      · have h : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
        change Fin.snoc a x j.castSucc.castSucc - ρ (Fin.snoc a x j.castSucc.succ) = _
        rw [h, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact congrFun ha j

theorem rectangularDifference_surjective (ρ : V →ₗ[k] V) (n : ℕ) :
    Function.Surjective (rectangularDifference ρ n) := by
  intro b
  obtain ⟨a, ha, _⟩ := rectangularDifference_lift ρ n b 0
  exact ⟨a, ha⟩

end LinearMap.CountableRoos
