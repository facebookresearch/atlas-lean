/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Basic

/-!
# Classical Euclidean function on an integral domain

A natural-number-valued Euclidean function in the multiplicatively monotone convention,
with the division property.

Sources: K. Conrad, *Remarks about Euclidean domains*, Definitions 1.1--1.2,
https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf; T. W. Judson,
*Abstract Algebra: Theory and Applications*, Integral Domains, Euclidean domains
subsection.
-/

namespace WantedExt.RingTheory.ClassicalEuclideanFunctionWanted

/-- **Classical Euclidean function.** Let $R$ be a commutative integral domain and
$d : R \setminus \{0\} \to \mathbb{N}$. Then $d$ is a classical Euclidean function if
$d(a) \le d(ab)$ for all nonzero $a, b \in R$, and for every $x \in R$ and nonzero
$b \in R$ there is $q \in R$ with $r = x - bq$ either zero or nonzero with
$d(r) < d(b)$.

Source: K. Conrad, *Remarks about Euclidean domains*, Definition 1.1,
https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf. -/
public def_wanted IsClassicalEuclideanFunction (R : Type*) [CommRing R] [IsDomain R]
    (d : { a : R // a ≠ 0 } → ℕ) : Prop

end WantedExt.RingTheory.ClassicalEuclideanFunctionWanted
