/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation
public import Mathlib.Algebra.Algebra.Subalgebra.Directed

/-!
# Tensor evaluation on a directed supremum of scalar function algebras

Every tensor over the supremum uses scalar functions from a single stage of the directed
family. Consequently its simultaneous evaluation belongs to the range at that stage.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace Subalgebra

variable {R X B ι : Type*} [CommSemiring R] [Semiring B] [Algebra R B]

/-- Including the scalar functions into a bigger subalgebra leaves their evaluation unchanged. -/
theorem tensorEvalPi_comp_inclusion {S T : Subalgebra R (X → R)} (h : S ≤ T) :
    (T.tensorEvalPi B).comp (Algebra.TensorProduct.map (inclusion h) (.id R B)) =
      S.tensorEvalPi B := by
  apply Algebra.TensorProduct.ext'
  intro s b
  funext x
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    tensorEvalPi_apply, tensorEval_tmul]
  rfl

/-- The range of simultaneous tensor evaluation is monotone in the scalar functions. -/
theorem tensorEvalPi_range_mono {S T : Subalgebra R (X → R)} (h : S ≤ T) :
    (S.tensorEvalPi B).range ≤ (T.tensorEvalPi B).range := by
  rintro _ ⟨z, rfl⟩
  exact ⟨Algebra.TensorProduct.map (inclusion h) (.id R B) z,
    DFunLike.congr_fun (tensorEvalPi_comp_inclusion h) z⟩

/-- Every tensor over a nonempty directed supremum comes from one stage, by the tensor of
its inclusion and the identity on coefficients. -/
theorem exists_tensor_of_directed_iSup [Nonempty ι] (S : ι → Subalgebra R (X → R))
    (hS : Directed (· ≤ ·) S) (z : (⨆ i, S i : Subalgebra R (X → R)) ⊗[R] B) :
    ∃ (i : ι) (t : S i ⊗[R] B),
      Algebra.TensorProduct.map (inclusion (le_iSup S i)) (.id R B) t = z := by
  have factor {i j : ι} (h : S i ≤ S j) (t : S i ⊗[R] B) :
      Algebra.TensorProduct.map (inclusion (le_iSup S j)) (.id R B)
          (Algebra.TensorProduct.map (inclusion h) (.id R B) t) =
        Algebra.TensorProduct.map (inclusion (le_iSup S i)) (.id R B) t := by
    have hh : (inclusion (le_iSup S j)).comp (inclusion h) = inclusion (le_iSup S i) :=
      AlgHom.ext fun _ ↦ rfl
    have hc := Algebra.TensorProduct.map_comp (inclusion (le_iSup S j)) (inclusion h)
      (AlgHom.id R B) (AlgHom.id R B)
    rw [AlgHom.id_comp, hh] at hc
    exact (DFunLike.congr_fun hc t).symm
  induction z using TensorProduct.inductionOn with
  | tmul f b =>
    have hf : (f : X → R) ∈ ⋃ i, (S i : Set (X → R)) := by
      rw [← Subalgebra.coe_iSup_of_directed hS]
      exact f.property
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hf
    exact ⟨i, (⟨f.val, hi⟩ : S i) ⊗ₜ[R] b, rfl⟩
  | add z w hz hw =>
    obtain ⟨i, t, rfl⟩ := hz
    obtain ⟨j, u, rfl⟩ := hw
    obtain ⟨k, hik, hjk⟩ := hS i j
    refine ⟨k, Algebra.TensorProduct.map (inclusion hik) (.id R B) t +
      Algebra.TensorProduct.map (inclusion hjk) (.id R B) u, ?_⟩
    rw [map_add, factor hik, factor hjk]

/-- The ranges of a nonempty directed family have supremum the range of evaluation on its
supremum. This is an equality of subalgebras of coefficient-valued functions. -/
theorem tensorEvalPi_range_iSup_of_directed [Nonempty ι] (S : ι → Subalgebra R (X → R))
    (hS : Directed (· ≤ ·) S) :
    ((⨆ i, S i).tensorEvalPi B).range = ⨆ i, ((S i).tensorEvalPi B).range := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨i, t, rfl⟩ := exists_tensor_of_directed_iSup S hS z
    apply (le_iSup (fun i ↦ ((S i).tensorEvalPi B).range) i)
    exact ⟨t, (DFunLike.congr_fun (tensorEvalPi_comp_inclusion (le_iSup S i)) t).symm⟩
  · exact iSup_le fun i ↦ tensorEvalPi_range_mono (le_iSup S i)

end Subalgebra
