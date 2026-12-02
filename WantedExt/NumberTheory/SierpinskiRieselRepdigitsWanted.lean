/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.NumberTheory.InfiniteRieselRepdigits
public import MathlibExt.NumberTheory.InfiniteRieselRepintegers
public import MathlibExt.NumberTheory.InfiniteSierpinskiRepintegers
public import MathlibExt.NumberTheory.PrimitiveDivisor
public import MathlibExt.NumberTheory.RieselRepdigit101
public import MathlibExt.NumberTheory.SierpinskiRepinteger18107
public import MathlibExt.NumberTheory.SierpinskiRieselRepdigitsInfiniteRieselRepunitsModTwoPow64SubOne
public import MathlibExt.NumberTheory.SierpinskiRieselRepdigitsInfiniteSierpinskiRepdigits
public import MathlibExt.NumberTheory.RieselRepinteger18107
public import MathlibExt.NumberTheory.SierpinskiRepunitsMod641
public import MathlibExt.NumberTheory.SierpinskiRepstring659

/-!
# Further results on Sierpiński and Riesel repdigits, repintegers and repstrings

Statements from Bispels et al., *On Sierpiński and Riesel Repdigits and Repintegers*,
INTEGERS 26 (2026), Article A12.
-/

namespace MetaMathlibExt

@[expose] public section


/-- **Repdigits with digit 41 that are Sierpiński numbers.** Let $b$ and $t$ be natural numbers
with $b \equiv 87 \pmod{11184810}$ and $t \equiv 59 \pmod{120}$. Then the base-$b$ repdigit
$41_b^{(t)} = 41\,(b^t - 1)/(b - 1)$ is a Sierpiński number. Since $b \ge 87 > 41$, its $t$
base-$b$ digits all equal $41$.

Source: Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann and Wong, *On Sierpiński and
Riesel Repdigits and Repintegers*, INTEGERS 26 (2026), Article A12, Theorem 3.9
(`integers-2026-A12-thm-3-9`). -/
public theorem_wanted isSierpinskiNumber_repstring_41 {b t : ℕ} (hb : b ≡ 87 [MOD 11184810])
    (ht : t ≡ 59 [MOD 120]) : IsSierpinskiNumber (repstring b 41 0 t)

/-- **Binary repstrings of 659 that are Riesel numbers.** For every natural number $t$ with
$t \equiv 1369 \pmod{2730}$ or $t \equiv 2599 \pmod{2730}$, the binary repstring
$659_2^{(2;t)} = 659\,(2^{12t} - 1)/(2^{12} - 1)$ is a Riesel number. Its binary expansion is that
of $659$ (ten binary digits) written $t$ times with two zeros between consecutive copies.

Source: Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann and Wong, *On Sierpiński and
Riesel Repdigits and Repintegers*, INTEGERS 26 (2026), Article A12, Theorem 4.4
(`integers-2026-A12-thm-4-4`). -/
public theorem_wanted isRieselNumber_repstring_659 {t : ℕ}
    (ht : t ≡ 1369 [MOD 2730] ∨ t ≡ 2599 [MOD 2730]) : IsRieselNumber (repstring 2 659 2 t)

/-- **Theorem 4.6 (Sierpiński and Riesel repstring coverings correspond).** Let $k \ge 1$,
$\mathfrak{t} \ge 1$, $w \ge 1$ and $z \ge 0$ be natural numbers. There is a single finite set
of triples that is Sierpiński covering data for the $2$-repstring $k_2^{(z;t)}$ for every
$t \ge 1$ with $t \equiv \mathfrak{t} \pmod{w}$ if and only if there is a single finite set
of triples that is Riesel covering data for $k_2^{(z;t')}$ for every $t' \ge 1$ with
$t' \equiv -\mathfrak{t} \pmod{w}$.

Source: Bispels, Cohen, Harrington, Lowrance, Pontes, Schaumann and Wong, *On Sierpiński and
Riesel Repdigits and Repintegers*, INTEGERS 26 (2026), Article A12, Theorem 4.6
(`integers-2026-A12-thm-4-6`). -/
public theorem_wanted sierpinskiCoveringData_repstring_iff_riesel {k 𝔱 w : ℕ} (hk : 1 ≤ k)
    (h𝔱 : 1 ≤ 𝔱) (hw : 1 ≤ w) (z : ℕ) :
    (∃ S : Finset (ℕ × ℕ × ℕ), ∀ t : ℕ, 1 ≤ t → t ≡ 𝔱 [MOD w] →
        IsSierpinskiCoveringData (repstring 2 k z t) S) ↔
      ∃ S' : Finset (ℕ × ℕ × ℕ), ∀ t' : ℕ, 1 ≤ t' → (t' : ℤ) ≡ -(𝔱 : ℤ) [ZMOD w] →
        IsRieselCoveringData (repstring 2 k z t') S'

end

end MetaMathlibExt
