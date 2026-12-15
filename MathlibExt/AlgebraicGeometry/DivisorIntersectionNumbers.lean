/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Intersection numbers of divisors

Divisors on a scheme `V` are Mathlib's Weil divisors
(`AlgebraicGeometry.AlgebraicCycle.IsWeilDivisor`): algebraic cycles `D : AlgebraicCycle V ℤ`,
integer-valued functions on the points of `V` with locally finite support, supported on the
points of coheight one. Such a point stands for the prime divisor of which it is the generic
point. This file defines the support of a divisor and, on an integral, locally Noetherian scheme,
linear equivalence, through Mathlib's order of vanishing `AlgebraicGeometry.Scheme.ord`, and
local equations.

For a scheme `V` over a field `k`, it defines Milne's local intersection number
`(D₁ ⋯ Dₙ)_P = dim_k 𝒪_P / (f₁, …, fₙ)` of divisors with local equations `fᵢ` at a point `P`;
the intersection number `(D₁ ⋯ Dₙ)`, the sum of the local numbers over the points of the
intersection of the supports; its extension to divisors that are not effective through their
positive and negative parts; and the number computed through linearly equivalent divisors that
intersect properly.

## Main definitions

* `divisorSupport`: the support of a divisor.
* `IsLinearlyEquivalent`: linear equivalence of divisors.
* `IsLocalEquation`: a local equation of a divisor at a point.
* `IntersectProperlyAt`, `IntersectProperly`: proper intersection of `n` divisors.
* `stalkScalar`: the `k`-algebra structure of a local ring of a scheme over `k`.
* `localIntersectionNumber`, `properIntersectionNumber`, `intersectionNumber`,
  `intersectionNumberOfRepresentatives`: the intersection numbers.

## References

* [J. S. Milne, *Algebraic Geometry* (Chapter 12, pp. 181–184)][milne2008ag]
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Order

universe u

namespace MathlibExt.AlgebraicGeometry.DivisorIntersectionNumbers

variable {V : Scheme.{u}}

/-- **Support of a divisor.** For an algebraic cycle $D$ on a scheme $V$ with integer coefficients
(`AlgebraicGeometry.AlgebraicCycle`), the support $|D|$ is the union of the closures
$\overline{\{x\}}$ of the points $x$ with $D(x) \ne 0$. For a Weil divisor $D = \sum_Z n_Z Z$
(`AlgebraicGeometry.AlgebraicCycle.IsWeilDivisor`), whose prime divisors $Z$ are the closures of
its points of coheight one, this is the union of the $Z$ with $n_Z \ne 0$.

Source: [J. S. Milne, *Algebraic Geometry* (Chapter 12, p. 181)][milne2008ag]. -/
def divisorSupport (D : AlgebraicCycle V ℤ) : Set V :=
  ⋃ x ∈ D.support, closure {x}

/-- **Linear equivalence of divisors.** Let $V$ be an integral, locally Noetherian scheme with
function field $K$. Algebraic cycles $D$ and $D'$ on $V$ with integer coefficients are linearly
equivalent, $D \sim D'$, if $D - D'$ is the divisor of a nonzero $f \in K$:
$D(x) - D'(x) = \operatorname{ord}_x(f)$ at every point $x$ of $V$. Here
$\operatorname{ord}_x(f)$ is Mathlib's order of vanishing `AlgebraicGeometry.Scheme.ord`: at a
point of coheight one, the order of $f$ along the prime divisor $\overline{\{x\}}$, and $0$ at
every other point.

Source: [J. S. Milne, *Algebraic Geometry* (Chapter 12, pp. 181–182)][milne2008ag], for divisors
on a normal irreducible variety, where the order along a prime divisor is the valuation of its
discrete valuation ring. -/
def IsLinearlyEquivalent [IsIntegral V] [IsLocallyNoetherian V] (D D' : AlgebraicCycle V ℤ) :
    Prop :=
  ∃ f : V.functionField, f ≠ 0 ∧ ∀ x : V, D x - D' x = V.ord f x

/-- **Local equation of a divisor at a point.** Let $V$ be an integral, locally Noetherian scheme,
$D$ an algebraic cycle on $V$ with integer coefficients and $P \in V$. An element $f$ of the local
ring $\mathcal O_P$ is a local equation of $D$ at $P$ if $f \ne 0$ and
$\operatorname{ord}_x(f) = D(x)$ for every point $x$ of coheight one with
$P \in \overline{\{x\}}$, that is for the generic point of every prime divisor through $P$, where
$\operatorname{ord}_x$ is Mathlib's order of vanishing `AlgebraicGeometry.Scheme.ord`.

Source: [J. S. Milne, *Algebraic Geometry* (Chapter 12, p. 182)][milne2008ag], where $f$ is a
local equation for a divisor $D$ on an open set $U$ if the restrictions of $D$ and of
$\operatorname{div}(f)$ to $U$ agree; the form at the local ring $\mathcal O_P$ is derived
here. -/
def IsLocalEquation [IsIntegral V] [IsLocallyNoetherian V] (D : AlgebraicCycle V ℤ) (P : V)
    (f : V.presheaf.stalk P) : Prop :=
  f ≠ 0 ∧ ∀ x : V, coheight x = 1 → x ⤳ P →
    V.ord (algebraMap (V.presheaf.stalk P) V.functionField f) x = D x

/-- **Proper intersection at a point.** Divisors $D_1, \ldots, D_n$ on a scheme $V$, algebraic
cycles with integer coefficients, intersect properly at $P \in V$ if $P$ is an isolated point of
$|D_1| \cap \ldots \cap |D_n|$ (`divisorSupport`): some open subset $U$ of $V$ has
$U \cap |D_1| \cap \ldots \cap |D_n| = \{P\}$. For $n = 0$ the intersection is all of $V$.

Source: [J. S. Milne, *Algebraic Geometry* (Chapter 12, pp. 182–183)][milne2008ag], for effective
divisors. -/
def IntersectProperlyAt {n : ℕ} (D : Fin n → AlgebraicCycle V ℤ) (P : V) : Prop :=
  ∃ U : Set V, IsOpen U ∧ U ∩ ⋂ i, divisorSupport (D i) = {P}

/-- **Proper intersection.** Divisors $D_1, \ldots, D_n$ on a scheme $V$, algebraic cycles with
integer coefficients, intersect properly if they intersect properly at every point of
$|D_1| \cap \ldots \cap |D_n|$ (`IntersectProperlyAt`).

Source: [J. S. Milne, *Algebraic Geometry* (Chapter 12, p. 183)][milne2008ag], for effective
divisors; the source applies the notion to all divisors on p. 184. -/
def IntersectProperly {n : ℕ} (D : Fin n → AlgebraicCycle V ℤ) : Prop :=
  ∀ P ∈ ⋂ i, divisorSupport (D i), IntersectProperlyAt D P

variable (k : Type u) [Field k] [V.Over (Spec (.of k))]

/-- **The $k$-algebra structure of a local ring.** For a scheme $V$ over a field $k$ and
$P \in V$, the ring homomorphism $k \to \mathcal O_P$ that makes the local ring $\mathcal O_P$ a
$k$-algebra: the isomorphism $k \cong \Gamma(\operatorname{Spec} k)$, followed by the structure
morphism $V \to \operatorname{Spec} k$ on global sections and by the germ at $P$. -/
def stalkScalar (P : V) : k →+* V.presheaf.stalk P :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (V ↘ Spec (.of k)).appTop ≫ V.presheaf.germ ⊤ P trivial).hom

/-- **Local intersection number.** Let $V$ be an integral, locally Noetherian scheme over a field
$k$, let $D_1, \ldots, D_n$ be divisors on $V$, algebraic cycles with integer coefficients, and
$P \in V$. If each $D_i$ has a local equation $f_i$ at $P$ (`IsLocalEquation`), then
$(D_1 \cdots D_n)_P = \dim_k \mathcal O_P / (f_1, \ldots, f_n)$ for one such choice of the $f_i$,
with $\mathcal O_P$ a $k$-algebra through `stalkScalar`, the dimension being read as $0$ when it
is infinite. If some $D_i$ has no local equation at $P$, the number is $0$.

Source: [J. S. Milne, *Algebraic Geometry* (Chapter 12, p. 183)][milne2008ag], for effective
divisors that intersect properly at $P$ on a nonsingular variety of dimension $n$ over a perfect
field. -/
def localIntersectionNumber [IsIntegral V] [IsLocallyNoetherian V] {n : ℕ}
    (D : Fin n → AlgebraicCycle V ℤ) (P : V) : ℕ :=
  open Classical in
  if h : ∃ f : Fin n → V.presheaf.stalk P, ∀ i, IsLocalEquation (D i) P (f i) then
    letI : Algebra k (V.presheaf.stalk P) := (stalkScalar k P).toAlgebra
    Module.finrank k (V.presheaf.stalk P ⧸ Ideal.span (Set.range h.choose))
  else 0

/-- **Intersection number of divisors that intersect properly.** For divisors
$D_1, \ldots, D_n$ on an integral, locally Noetherian scheme $V$ over a field $k$, algebraic
cycles with integer coefficients, $(D_1 \cdots D_n)$ is the sum of the local intersection numbers
$(D_1 \cdots D_n)_P$ (`localIntersectionNumber`) over the points $P$ of
$|D_1| \cap \ldots \cap |D_n|$. The sum is read as $0$ when this set is infinite.

Source: [J. S. Milne, *Algebraic Geometry* (Chapter 12, p. 183)][milne2008ag], for effective
divisors that intersect properly. -/
def properIntersectionNumber [IsIntegral V] [IsLocallyNoetherian V] {n : ℕ}
    (D : Fin n → AlgebraicCycle V ℤ) : ℕ :=
  ∑ᶠ (P : V) (_ : P ∈ ⋂ i, divisorSupport (D i)), localIntersectionNumber k D P

/-- **Intersection number of divisors.** For divisors $D_1, \ldots, D_n$ on an integral, locally
Noetherian scheme $V$ over a field $k$, algebraic cycles with integer coefficients, write
$D_i = D_i^+ - D_i^-$ with $D_i^+$ and $D_i^-$ the positive and negative parts of $D_i$, which
are effective. Then $(D_1 \cdots D_n)$ is the sum, over all choices of signs
$\varepsilon_1, \ldots, \varepsilon_n \in \{+, -\}$, of
$(-1)^m (D_1^{\varepsilon_1} \cdots D_n^{\varepsilon_n})$, where $m$ is the number of minus signs
and each term is the number `properIntersectionNumber` of the effective divisors
$D_i^{\varepsilon_i}$.

Source: [J. S. Milne, *Algebraic Geometry* (Chapter 12, p. 184)][milne2008ag], which extends the
intersection number to all divisors that intersect properly since every divisor is the difference
of two effective divisors; the formula through positive and negative parts is derived here. -/
def intersectionNumber [IsIntegral V] [IsLocallyNoetherian V] {n : ℕ}
    (D : Fin n → AlgebraicCycle V ℤ) : ℤ :=
  ∑ s : Fin n → Bool, (∏ i, if s i then (1 : ℤ) else -1) *
    (properIntersectionNumber k (fun i ↦ if s i then (D i)⁺ else (D i)⁻) : ℤ)

/-- **Intersection number through linearly equivalent divisors.** For divisors
$D_1, \ldots, D_n$ on an integral, locally Noetherian scheme $V$ over a field $k$, algebraic
cycles with integer coefficients: the intersection number $(D_1' \cdots D_n')$
(`intersectionNumber`) of divisors $D_1', \ldots, D_n'$ that intersect properly and satisfy
$D_i' \sim D_i$ for each $i$, for one such choice. If there are no such divisors, the number is
$0$.

Source: [J. S. Milne, *Algebraic Geometry* (Chapter 12, p. 184)][milne2008ag], the definition after
Lemma 12.8, on a complete nonsingular variety over a perfect field. -/
def intersectionNumberOfRepresentatives [IsIntegral V] [IsLocallyNoetherian V] {n : ℕ}
    (D : Fin n → AlgebraicCycle V ℤ) : ℤ :=
  open Classical in
  if h : ∃ D' : Fin n → AlgebraicCycle V ℤ,
      (∀ i, IsLinearlyEquivalent (D' i) (D i)) ∧ IntersectProperly D' then
    intersectionNumber k h.choose
  else 0

end MathlibExt.AlgebraicGeometry.DivisorIntersectionNumbers
