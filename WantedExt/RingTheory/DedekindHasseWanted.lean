/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Ideal.Span

/-!
# The Dedekind–Hasse criterion for principal ideal domains
-/

@[expose] public section

namespace WantedExt.RingTheory.DedekindHasseWanted

/-- **Dedekind–Hasse criterion.** An integral domain `R` is a principal ideal domain if and
only if it admits `f : R → ℕ` vanishing exactly at zero such that, for nonzero `a` and `b`
with `b ∤ a`, some coefficients `l m : R` satisfy `0 < f (l * a - m * b) < f b`.

Source: Franz Lemmermeyer, *The Euclidean algorithm in algebraic number fields*,
Expo. Math. 13 (1995), 385–416, updated 14 February 2004, Proposition 2.4:
http://www.fen.bilkent.edu.tr/~franz/publ/survey.pdf.
The source's unexplained (E1) is interpreted here as its condition (1), vanishing exactly
at zero. The restriction `b ≠ 0` excludes the impossible bound `f _ < f 0 = 0`.
-/
theorem_wanted isPrincipalIdealRing_iff_exists_dedekindHasseNorm
    (R : Type*) [CommRing R] [IsDomain R] :
    IsPrincipalIdealRing R ↔
      ∃ f : R → ℕ, (∀ a : R, f a = 0 ↔ a = 0) ∧
        ∀ a b : R, a ≠ 0 → b ≠ 0 → ¬ b ∣ a →
          ∃ l m : R, 0 < f (l * a - m * b) ∧ f (l * a - m * b) < f b

end WantedExt.RingTheory.DedekindHasseWanted
