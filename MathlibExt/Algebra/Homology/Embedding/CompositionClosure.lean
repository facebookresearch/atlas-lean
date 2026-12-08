/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.Composition

/-!
# Closure conditions for composite shape embeddings

The native composite embedding preserves relation reflection and closure
of the image under incoming or outgoing edges. Each closure proof first
lifts an ambient edge through the second embedding and then through the
first. No condition on predecessors outside either image is imposed.
-/

@[expose] public section

universe w₀ w₁ w₂ w₃

namespace ComplexShape.Embedding

variable {I₀ : Type w₀} {I₁ : Type w₁} {I₂ : Type w₂} {I₃ : Type w₃}
  {c₀ : ComplexShape I₀} {c₁ : ComplexShape I₁}
  {c₂ : ComplexShape I₂} {c₃ : ComplexShape I₃}
  (e₁ : c₀.Embedding c₁) (e₂ : c₁.Embedding c₂)

instance [e₁.IsRelIff] [e₂.IsRelIff] : (e₁.comp e₂).IsRelIff where
  rel' i j h := (e₁.rel_iff i j).1 ((e₂.rel_iff (e₁.f i) (e₁.f j)).1 h)

instance [e₁.IsTruncGE] [e₂.IsTruncGE] : (e₁.comp e₂).IsTruncGE where
  mem_next {j k₂} h := by
    obtain ⟨k₁, hk₁⟩ := e₂.mem_next h
    rw [← hk₁] at h
    obtain ⟨k₀, hk₀⟩ := e₁.mem_next ((e₂.rel_iff (e₁.f j) k₁).1 h)
    exact ⟨k₀, (congrArg e₂.f hk₀).trans hk₁⟩

instance [e₁.IsTruncLE] [e₂.IsTruncLE] : (e₁.comp e₂).IsTruncLE where
  mem_prev {i₂ j} h := by
    obtain ⟨i₁, hi₁⟩ := e₂.mem_prev h
    rw [← hi₁] at h
    obtain ⟨i₀, hi₀⟩ := e₁.mem_prev ((e₂.rel_iff i₁ (e₁.f j)).1 h)
    exact ⟨i₀, (congrArg e₂.f hi₀).trans hi₁⟩

/-- The native composition has the same injective index map under either
parenthesization. Its relation witnesses are proofs of the same edges. -/
@[simp]
theorem comp_assoc (e₃ : c₂.Embedding c₃) :
    (e₁.comp e₂).comp e₃ = e₁.comp (e₂.comp e₃) := rfl

end ComplexShape.Embedding
