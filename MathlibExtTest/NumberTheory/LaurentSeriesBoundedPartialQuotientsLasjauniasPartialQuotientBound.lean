/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLasjauniasPartialQuotientBound
import Mathlib.Data.ZMod.Basic
import MathlibExt.NumberTheory.LaurentSeriesConvergentProperties

/-!
# Tests for Lasjaunias's partial quotient bound

Over the fields with two and three elements, a nonsquare reduced numerator at the initial
convergent, or a noncube reduced denominator at the next convergent, forces the determinant's
degree to exceed twice the gcd's degree by at least two.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Lemma 5 (quoting Lasjaunias, Lemma 1) (`integers-2026-A57-lem-5`).
-/

namespace MathlibExtTest.NumberTheory
namespace LaurentSeriesBoundedPartialQuotientsLasjauniasPartialQuotientBound

open MetaMathlibExt

example (A B C D : Polynomial (ZMod 2))
    (hΔ : A * D - B * C ≠ 0) (hC : C ≠ 0) (α : LaurentSeries (ZMod 2))
    (hα : LaurentIsIrrational α)
    (hfix : α = (polyToLaurentInv A * α ^ 2 + polyToLaurentInv B) /
      (polyToLaurentInv C * α ^ 2 + polyToLaurentInv D))
    (P Q : Polynomial (ZMod 2)) (hPQ : IsCoprime P Q) (hQ : Q ≠ 0)
    (hconv : polyToLaurentInv P * laurentConvDen α 1 =
      polyToLaurentInv Q * laurentConvNum α 1)
    (hclose : (α - polyToLaurentInv A / polyToLaurentInv C).order <
      (α - polyToLaurentInv P / polyToLaurentInv Q).order)
    (hpow : ¬ ∃ T : Polynomial (ZMod 2),
      (D * P - B * Q) / gcd (D * P - B * Q) (-C * P + A * Q) = T ^ 2) :
    2 * (gcd (D * P - B * Q) (-C * P + A * Q)).natDegree + 2 ≤
      (A * D - B * C).natDegree := by
  have h := lasjaunias_partialQuotient_bound A B C D hΔ hC α hα
    (by simpa using hfix) 0 P Q hPQ hQ hconv hclose (Or.inl (by simpa using hpow))
  change -(laurentPartialQuotient α 1).order <
    ((A * D - B * C).natDegree : ℤ) -
      2 * (gcd (D * P - B * Q) (-C * P + A * Q)).natDegree at h
  have hb : (laurentPartialQuotient α 1).order < 0 := by
    have hden := (laurentConvergent_properties α hα).2.2.1 1 (by omega)
    simpa [laurentConvDen] using hden.2
  omega

example (A B C D : Polynomial (ZMod 3))
    (hΔ : A * D - B * C ≠ 0) (hC : C ≠ 0) (α : LaurentSeries (ZMod 3))
    (hα : LaurentIsIrrational α)
    (hfix : α = (polyToLaurentInv A * α ^ 3 + polyToLaurentInv B) /
      (polyToLaurentInv C * α ^ 3 + polyToLaurentInv D))
    (P Q : Polynomial (ZMod 3)) (hPQ : IsCoprime P Q) (hQ : Q ≠ 0)
    (hconv : polyToLaurentInv P * laurentConvDen α 2 =
      polyToLaurentInv Q * laurentConvNum α 2)
    (hclose : (α - polyToLaurentInv A / polyToLaurentInv C).order <
      (α - polyToLaurentInv P / polyToLaurentInv Q).order)
    (hpow : ¬ ∃ T : Polynomial (ZMod 3),
      (-C * P + A * Q) / gcd (D * P - B * Q) (-C * P + A * Q) = T ^ 3) :
    2 * (gcd (D * P - B * Q) (-C * P + A * Q)).natDegree + 2 ≤
      (A * D - B * C).natDegree := by
  have h := lasjaunias_partialQuotient_bound A B C D hΔ hC α hα
    (by simpa using hfix) 1 P Q hPQ hQ hconv hclose (Or.inr (by simpa using hpow))
  change -(laurentPartialQuotient α 2).order <
    ((A * D - B * C).natDegree : ℤ) -
      2 * (gcd (D * P - B * Q) (-C * P + A * Q)).natDegree at h
  have hp := laurentConvergent_properties α hα
  have hd := (hp.2.2.1 2 (by omega)).2
  have hsum := hp.2.2.2.1 2 (by omega)
  have hsum1 := hp.2.2.2.1 1 (by omega)
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (2 : ℕ)), ← hsum1] at hsum
  change (laurentConvDen α 3).order =
    (laurentConvDen α 2).order + (laurentPartialQuotient α 2).order at hsum
  change (laurentConvDen α 3).order < (laurentConvDen α 2).order at hd
  have hb : (laurentPartialQuotient α 2).order < 0 := by omega
  omega

end LaurentSeriesBoundedPartialQuotientsLasjauniasPartialQuotientBound
end MathlibExtTest.NumberTheory
