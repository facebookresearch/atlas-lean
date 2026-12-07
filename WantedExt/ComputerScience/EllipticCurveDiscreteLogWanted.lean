/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The elliptic-curve discrete logarithm problem

K. E. Lauter and K. E. Stange, *The elliptic curve discrete logarithm problem and equivalent hard
problems for elliptic divisibility sequences*, SAC 2008, LNCS 5381, Springer, 2009
(arXiv:0803.0728v2), Problem 1; S. D. Galbraith, *Mathematics of Public Key Cryptography*,
Cambridge University Press, 2012, Definition 13.0.1 and the introduction to Chapter 13.

An elliptic curve over the finite field `F` is a Weierstrass curve `W` with `W.IsElliptic`, and
its group `E(F)` is Mathlib's `W.toAffine.Point`: the affine solutions over `F` together with the
point at infinity `0`, under the chord-and-tangent law written additively. The multiple `[k]P`
of a point by an integer `k` is `k • P`, and the cyclic subgroup `⟨P⟩` is
`AddSubgroup.zmultiples P`, the additive form of `Subgroup.zpowers`.

An instance of the problem is a pair of points `P, Q` with `Q ∈ ⟨P⟩`; a solution is an integer
`k` with `k • P = Q`. The statement below records that the solutions form exactly one residue
class modulo the order `addOrderOf P` of `P`, with a representative in `[0, addOrderOf P)`, which
is the answer usually asked for.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.EllipticCurveDiscreteLog

/-- **Solutions of the elliptic-curve discrete logarithm problem.** Let $F$ be a finite field, let
$E$ be an elliptic curve over $F$ given by a Weierstrass equation, and let $P, Q \in E(F)$ with
$Q$ in the cyclic subgroup $\langle P \rangle$, so that $(E, P, Q)$ is an instance of the ECDLP.
Let $n$ be the order of $P$. Then there is an integer $0 \le k < n$ such that, for every integer
$m$, $Q = [m]P$ if and only if $m \equiv k \pmod n$. So the solutions of the instance form one
residue class modulo $n$, and $k$ is its unique representative in $\{0, \dots, n - 1\}$. For
$P = O$ this gives $n = 1$, $Q = O$ and $k = 0$.

Here $E(F)$ consists of the affine solutions over $F$ and the point at infinity $O$, under the
chord-and-tangent law written additively, and $[m]P$ is the $m$-fold sum of $P$, with $[0]P = O$
and $[-m]P = -[m]P$.

Sources: K. E. Lauter and K. E. Stange, SAC 2008 (arXiv:0803.0728v2), Problem 1 (ECDLP);
S. D. Galbraith, *Mathematics of Public Key Cryptography*, Definition 13.0.1 and the
introduction to Chapter 13. -/
theorem_wanted exists_lt_addOrderOf_zsmul_eq_iff_modEq {F : Type*} [Field F] [Finite F]
    [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic] (P Q : W.toAffine.Point)
    (hQ : Q ∈ AddSubgroup.zmultiples P) :
    ∃ k : ℕ, k < addOrderOf P ∧ ∀ m : ℤ, m • P = Q ↔ m ≡ k [ZMOD addOrderOf P]

end Cslib.Crypto.PublicKey.EllipticCurveDiscreteLog

end
