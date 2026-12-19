/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Transcendence bases exist and have the same cardinality

A field extension has a transcendence basis (`exists_isTranscendenceBasis`), and any two
transcendence bases indexed in one universe have the same cardinality
(`IsTranscendenceBasis.cardinalMk_eq`).

Source: The Stacks Project, Lemma 9.26.3 (Tag 030F).
-/

universe u v w

namespace MetaMathlibExt

@[expose] public section

/-- **Transcendence bases exist and any two have the same cardinality.** Let $E/F$ be a field
extension. Then $E$ has a transcendence basis over $F$, and any two transcendence bases of $E$ over
$F$ have the same cardinality, whether they are finite or infinite.

Source: The Stacks Project, Section 9.26, Lemma 9.26.3
(<https://stacks.math.columbia.edu/tag/030F>). -/
public theorem exists_isTranscendenceBasis_and_cardinalMk_eq (F : Type u) (E : Type v)
    [Field F] [Field E] [Algebra F E] :
    (∃ s : Set E, IsTranscendenceBasis F ((↑) : s → E)) ∧
      ∀ {ι : Type w} {ι' : Type w} {x : ι → E} {y : ι' → E},
        IsTranscendenceBasis F x → IsTranscendenceBasis F y →
          Cardinal.mk ι = Cardinal.mk ι' :=
  ⟨exists_isTranscendenceBasis F E, fun hx hy => hx.cardinalMk_eq hy⟩

end

end MetaMathlibExt
