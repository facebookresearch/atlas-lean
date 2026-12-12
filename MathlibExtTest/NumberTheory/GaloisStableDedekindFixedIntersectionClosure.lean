/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaloisStableDedekindFixedIntersectionClosure

open MetaMathlibExt

example {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (S : Subring L) [IsDedekindDomain S] [IsFractionRing S L]
    (stable : ∀ (σ : L ≃ₐ[K] L) (x : L), x ∈ S → σ x ∈ S) (x : S) :
    IsIntegral (↥(S ⊓ (algebraMap K L).range)) (x : L) :=
  (galois_stable_dedekind_fixed_intersection_closure K L S stable x).mp x.property
