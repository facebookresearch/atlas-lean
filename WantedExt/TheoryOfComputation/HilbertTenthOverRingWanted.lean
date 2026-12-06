/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.HilbertTenthOverRing

/-!
# Hilbert's tenth problem over a ring does not depend on the coding

The notions are in `CSLibExt.Computability.Decidability.HilbertTenthOverRing`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.HilbertTenthOverRingWanted

open Cslib.Decidability.HilbertTenth

/-- **Hilbert's tenth problem over a ring does not depend on the coding.** Let $R$ be a
commutative ring with $1$ and $A \subseteq R$ a countable subring. If two codings $E_1$ and $E_2$
of $A$ (equality, addition and multiplication computable on codes) can each be converted into the
other by a Turing machine, then Hilbert's tenth problem over $R$ with coefficients in $A$ is
decidable for $E_1$ exactly when it is decidable for $E_2$ (`HilbertTenthDecidable`). This is why
the sources leave the coding implicit.

Source: B. Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's
tenth problem over rings of algebraic integers*, ANTS-V, LNCS 2369, Springer, 2002, pp. 33–42,
introduction (arXiv:math/0204001); K. Eisenträger and A. Shlapentokh, *Hilbert's tenth problem
over function fields of positive characteristic not containing the algebraic closure of a finite
field*, J. Eur. Math. Soc. 19 (2017), 2103–2138, introduction (arXiv:1306.2669); J. Koenigsmann,
*Undecidability in number theory*, in Model Theory in Algebra, Analysis and Arithmetic, LNM 2111,
Springer, 2014, pp. 159–195, §§3, 5 (arXiv:1309.0441). -/
theorem_wanted hilbertTenthDecidable_congr {R : Type*} [CommRing R] (A : Subring R)
    {E₁ E₂ : Coding A} (h₁₂ : E₁.ConvertsTo E₂) (h₂₁ : E₂.ConvertsTo E₁) :
    HilbertTenthDecidable A E₁ ↔ HilbertTenthDecidable A E₂

/-- **Hilbert's tenth problem over a ring of algebraic numbers does not depend on the
presentation.** If two computable presentations $P_1$ and $P_2$ of the algebraic closure
$\overline{\mathbb{Q}}$ of $\mathbb{Q}$ can each be converted into the other by a Turing machine,
then for every subring $S \subseteq \overline{\mathbb{Q}}$, Hilbert's tenth problem over $S$ with
coefficients given as algebraic numbers (`HilbertTenthDecidableAlgebraic`) is decidable for $P_1$
exactly when it is decidable for $P_2$.

Source: B. Poonen, *Using elliptic curves of rank one towards the undecidability of Hilbert's
tenth problem over rings of algebraic integers*, ANTS-V, LNCS 2369, Springer, 2002, pp. 33–42,
introduction (arXiv:math/0204001); J. Koenigsmann, *Undecidability in number theory*, in Model
Theory in Algebra, Analysis and Arithmetic, LNM 2111, Springer, 2014, pp. 159–195, §§3, 5
(arXiv:1309.0441). -/
theorem_wanted hilbertTenthDecidableAlgebraic_congr
    {P₁ P₂ : ComputablePresentation (AlgebraicClosure ℚ)}
    (h₁₂ : P₁.toCoding.ConvertsTo P₂.toCoding) (h₂₁ : P₂.toCoding.ConvertsTo P₁.toCoding)
    (S : Subring (AlgebraicClosure ℚ)) :
    HilbertTenthDecidableAlgebraic P₁ S ↔ HilbertTenthDecidableAlgebraic P₂ S

end Cslib.HilbertTenthOverRingWanted
