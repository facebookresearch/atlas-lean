/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Spectrum.Maximal.Basic

/-!
# The Krull dimension as a supremum of heights

The Krull dimension of a commutative ring is the supremum of the heights of its prime ideals,
and also of its maximal ideals, with suprema taken in `WithBot ℕ∞`. For a nonzero ring these are
Mathlib's `Ideal.sup_isPrime_height_eq_ringKrullDim` and
`Ideal.sup_isMaximal_height_eq_ringKrullDim`; the zero ring has no prime ideals, and both sides
are `⊥`.

Source: The Stacks Project, Lemma 10.60.4 (Tag 00KG).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The Krull dimension of a ring is the supremum of the heights of its prime ideals.** Let $R$
be a commutative ring with identity. Then the Krull dimension of $R$ equals the supremum of the
heights $\operatorname{ht}(\mathfrak p)$ of the prime ideals $\mathfrak p$ of $R$, and it also
equals the supremum of the heights $\operatorname{ht}(\mathfrak m)$ of the maximal ideals
$\mathfrak m$ of $R$. The suprema are taken in $\{-\infty, 0, 1, 2, \dots\} \cup \{\infty\}$,
where the Krull dimension also lives, so that the supremum of the empty set is $-\infty$; the zero
ring has no prime ideals and dimension $-\infty$.

Source: The Stacks Project, version 58aa526, Section 10.60, Lemma 10.60.4
(<https://stacks.math.columbia.edu/tag/00KG>). -/
public theorem ringKrullDim_eq_iSup_height (R : Type*) [CommRing R] :
    ringKrullDim R = ⨆ p : PrimeSpectrum R, (p.asIdeal.height : WithBot ℕ∞) ∧
      ringKrullDim R = ⨆ m : MaximalSpectrum R, (m.asIdeal.height : WithBot ℕ∞) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : IsEmpty (PrimeSpectrum R) :=
      ⟨fun p => p.isPrime.ne_top (Subsingleton.elim _ _)⟩
    have : IsEmpty (MaximalSpectrum R) :=
      ⟨fun m => m.isMaximal.ne_top (Subsingleton.elim _ _)⟩
    rw [ringKrullDim_eq_bot_of_subsingleton, iSup_of_empty, iSup_of_empty]
    exact ⟨rfl, rfl⟩
  · constructor
    · rw [← Ideal.sup_isPrime_height_eq_ringKrullDim]
      have h : (⨆ (I : Ideal R) (_ : I.IsPrime), I.height) =
          ⨆ p : PrimeSpectrum R, p.asIdeal.height :=
        le_antisymm (iSup₂_le fun I hI => le_iSup_of_le ⟨I, hI⟩ le_rfl)
          (iSup_le fun p => le_iSup₂_of_le p.asIdeal p.isPrime le_rfl)
      rw [h, WithBot.coe_iSup (OrderTop.bddAbove _)]
    · rw [← Ideal.sup_isMaximal_height_eq_ringKrullDim]
      have h : (⨆ (I : Ideal R) (_ : I.IsMaximal), I.height) =
          ⨆ m : MaximalSpectrum R, m.asIdeal.height :=
        le_antisymm (iSup₂_le fun I hI => le_iSup_of_le ⟨I, hI⟩ le_rfl)
          (iSup_le fun m => le_iSup₂_of_le m.asIdeal m.isMaximal le_rfl)
      rw [h, WithBot.coe_iSup (OrderTop.bddAbove _)]

end

end MetaMathlibExt
