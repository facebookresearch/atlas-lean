/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.FraserKakeya

/-!
# Dvir's bound for finite-field Kakeya sets

Every Kakeya set in `F_q ^ d` has at least `C_d * q ^ d` points for a constant `C_d > 0`
depending only on `d`. The Alon–Tao argument written out in Dvir's paper (arXiv:0803.2336v3,
Section 1.1) gives the explicit bound `Nat.choose (q + d - 2) d`.
-/

@[expose] public section

namespace MathlibExt.Analysis.DvirKakeyaWanted
namespace Analysis.DvirKakeya

open MathlibExt.Combinatorics.FraserKakeyaWanted.Combinatorics.FraserKakeyaProblem in
/-- **Dvir's polynomial-method bound for finite-field Kakeya sets.** Let $d \ge 1$ and let $F_q$ be
a finite field with $q$ elements. Every Kakeya set $K \subseteq F_q^d$, that is, a set containing a
full affine line $\{a + t v : t \in F_q\}$ in every nonzero direction $v$, satisfies
$|K| \ge C_d q^d$ for a constant $C_d > 0$ depending only on $d$. Moreover, the proof of Theorem 3
of arXiv:0803.2336v3, an argument of N. Alon and T. Tao written out in Section 1.1 of that version,
gives the explicit bound $|K| \ge \binom{q+d-2}{d}$.

The hypothesis is stated with `IsKakeya`, which quantifies over all directions including zero;
for $d \ge 1$ this is equivalent to the nonzero-direction condition above, since a set
containing a line is nonempty.

Source: Z. Dvir, 'On the size of Kakeya sets in finite fields', J. Amer. Math. Soc. 22(4)
(2009), 1093–1097, https://doi.org/10.1090/s0894-0347-08-00607-3; theorem and section numbers
are those of the author's version arXiv:0803.2336v3 (2008), Theorem 1 and Theorem 3,
https://arxiv.org/abs/0803.2336v3. -/
public theorem_wanted dvir_kakeya_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F] (K : Finset (Space F d)),
      IsKakeya (K : Set (Space F d)) →
        C * (Fintype.card F : ℝ) ^ d ≤ K.card ∧
        Nat.choose (Fintype.card F + d - 2) d ≤ K.card

end Analysis.DvirKakeya

end MathlibExt.Analysis.DvirKakeyaWanted
