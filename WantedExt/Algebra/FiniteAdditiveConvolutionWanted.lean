/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finite additive convolution inequalities
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Algebra.FiniteAdditiveConvolutionWanted

open Polynomial

variable {F : Type} [Field F]

/-- The finite additive convolution of `p` and `q`. -/
@[nolint unusedArguments]
noncomputable def finiteAdditiveConvolution [CharZero F]
    (n : ℕ) (p q : Polynomial F) : Polynomial F :=
  let c := fun k => ∑ ij ∈ Finset.antidiagonal (k : ℕ),
      ((Nat.factorial (n - ij.1)) * (Nat.factorial (n - ij.2)) : F) /
        ((Nat.factorial n) * (Nat.factorial (n - k)) : F) * p.coeff (n - ij.1) *
        q.coeff (n - ij.2)
  ∑ k ∈ Finset.range (n + 1), c k • X ^ (n - k)

local notation p " (⊞_" n ")" q:65 => finiteAdditiveConvolution n p q

/-- The `Φ` potential of a polynomial. -/
noncomputable def Phi (p : Polynomial ℝ) : ENNReal :=
  if p.roots.Nodup then
    let roots := p.roots.toFinset
    (∑ i ∈ roots, (∑ j ∈ roots.erase i, 1 / (i - j)) ^ 2).toNNReal
  else
    ⊤

/-- The inverse-`Φ` superadditivity for convolutions. -/
def FourProp (p q : Polynomial ℝ) (n : ℕ) : Prop :=
  p.degree = n → p.roots.card = n → q.degree = n → q.roots.card = n →
    p.Monic → q.Monic → 1 / Phi p + 1 / Phi q ≤ 1 / Phi (p (⊞_n) q)

/-- The inequality holds for all degrees. -/
def fourPropAll : Prop :=
  ∀ (p q : Polynomial ℝ) (n : ℕ), FourProp p q n

/-- The inequality holds in degree 2. -/
def fourPropTwo : Prop :=
  ∀ (p q : Polynomial ℝ), FourProp p q 2

/-- The inequality holds in degree 3. -/
def fourPropThree : Prop :=
  ∀ (p q : Polynomial ℝ), FourProp p q 3

/--
Claimed to hold (unrefereed): Theorem B.1 proves the inequality for every degree n and all monic real-rooted p,
q including repeated roots (Phi = infinity convention, matching Phi's ⊤ branch); degrees 2 and 3
are special cases. Lean degenerate cases n = 0, 1 give ⊤ ≤ ⊤ (Phi = 0, 1/0 = ⊤ in ENNReal) and
are trivially true. All three targets hold. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Theorem B.1 of
arXiv:2602.05192v2 (Appendix B.4) proves the inequality for all monic real-rooted p, q of every
degree n, repeated roots included via Lemma B.2. Source: First Proof, arXiv:2602.05192v2,
Appendix B.4 (Garza Vargas, Srivastava, Stier), Theorem B.1,
https://arxiv.org/html/2602.05192v2. Moved from
`OpenConjectures/Algebra/FiniteAdditiveConvolution`.
-/
public theorem_wanted fourPropAll_holds : fourPropAll

/--
Claimed to hold (unrefereed): Theorem B.1 proves the inequality for every degree n and all monic real-rooted p,
q including repeated roots (Phi = infinity convention, matching Phi's ⊤ branch); degrees 2 and 3
are special cases. Lean degenerate cases n = 0, 1 give ⊤ ≤ ⊤ (Phi = 0, 1/0 = ⊤ in ENNReal) and
are trivially true. All three targets hold. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Degree-2 instance of
Theorem B.1 of arXiv:2602.05192v2 (Appendix B.4). Source: First Proof, arXiv:2602.05192v2,
Appendix B.4 (Garza Vargas, Srivastava, Stier), Theorem B.1,
https://arxiv.org/html/2602.05192v2. Moved from
`OpenConjectures/Algebra/FiniteAdditiveConvolution`.
-/
public theorem_wanted fourPropTwo_holds : fourPropTwo

/--
Claimed to hold (unrefereed): Theorem B.1 proves the inequality for every degree n and all monic real-rooted p,
q including repeated roots (Phi = infinity convention, matching Phi's ⊤ branch); degrees 2 and 3
are special cases. Lean degenerate cases n = 0, 1 give ⊤ ≤ ⊤ (Phi = 0, 1/0 = ⊤ in ENNReal) and
are trivially true. All three targets hold. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Degree-3 instance of
Theorem B.1 of arXiv:2602.05192v2 (Appendix B.4). Source: First Proof, arXiv:2602.05192v2,
Appendix B.4 (Garza Vargas, Srivastava, Stier), Theorem B.1,
https://arxiv.org/html/2602.05192v2. Moved from
`OpenConjectures/Algebra/FiniteAdditiveConvolution`.
-/
public theorem_wanted fourPropThree_holds : fourPropThree

end MathlibExt.Algebra.FiniteAdditiveConvolutionWanted
