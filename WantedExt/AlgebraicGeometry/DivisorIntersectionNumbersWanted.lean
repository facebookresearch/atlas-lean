/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Topology.KrullDimension
public import MathlibExt.AlgebraicGeometry.DivisorIntersectionNumbers
public import MathlibExt.AlgebraicGeometry.Variety

/-!
# Intersection numbers of divisors are invariant under linear equivalence

Milne's intersection numbers of divisors on an irreducible nonsingular variety over a perfect
field: they are finite and do not depend on the local equations, the local numbers are additive,
the intersection numbers extend to divisors that are not effective, and on a complete variety
they are invariant under linear equivalence, so that they can be computed through linearly
equivalent divisors that intersect properly. The numbers are defined in
`MathlibExt.AlgebraicGeometry.DivisorIntersectionNumbers`.

## References

* [J. S. Milne, *Algebraic Geometry* (Chapter 12, pp. 181–184)][milne2008ag]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace MathlibExt.AlgebraicGeometry.DivisorIntersectionNumbers

/-- **Intersection numbers of divisors are invariant under linear equivalence.** Let $k$ be a
perfect field and $V$ an irreducible nonsingular variety of dimension $n$ over $k$: a variety in
the sense of `AlgebraicGeometry.IsVariety` whose structure morphism $V \to \operatorname{Spec} k$
is smooth and whose underlying space is irreducible of Krull dimension $n$. Then $V$ is integral
and locally Noetherian, which the numbers of `DivisorIntersectionNumbers` require. Divisors are
Mathlib's Weil divisors: algebraic cycles on $V$ with integer coefficients that are supported on
the points of coheight one (`AlgebraicGeometry.AlgebraicCycle.IsWeilDivisor`). An effective
divisor is one with $D \ge 0$, $\sim$ is linear equivalence (`IsLinearlyEquivalent`) and $|D|$ is
the support of $D$ (`divisorSupport`).

1. Let $D_1, \ldots, D_n$ be effective divisors that intersect properly at $P$
   (`IntersectProperlyAt`). Then each $D_i$ has a local equation at $P$, and for any local
   equations $f_1, \ldots, f_n$ of $D_1, \ldots, D_n$ at $P$ (`IsLocalEquation`) the quotient
   $\mathcal O_P / (f_1, \ldots, f_n)$ is finite-dimensional over $k$, of dimension the local
   intersection number $(D_1 \cdots D_n)_P$ (`localIntersectionNumber`). Effective divisors
   intersect properly (`IntersectProperly`) if and only if $|D_1| \cap \ldots \cap |D_n|$ is
   finite.
2. Let $n \ge 1$ and $D_1, \ldots, D_n, D$ be effective divisors. If $D_1, \ldots, D_n$ and
   $D_1, \ldots, D_{n-1}, D$ intersect properly at $P$, then so do
   $D_1, \ldots, D_{n-1}, D_n + D$, and
   $(D_1 \cdots D_{n-1} \cdot (D_n + D))_P
   = (D_1 \cdots D_{n-1} \cdot D_n)_P + (D_1 \cdots D_{n-1} \cdot D)_P$.
   For effective divisors that intersect properly, the intersection number
   $(D_1 \cdots D_n)$ of all divisors (`intersectionNumber`) is the sum of the local numbers over
   the points of $|D_1| \cap \ldots \cap |D_n|$ (`properIntersectionNumber`).
3. Let $V$ be complete: its structure morphism is proper. If $n \ge 1$, $D_n \sim D_n'$, and
   $D_1, \ldots, D_n$ and $D_1, \ldots, D_{n-1}, D_n'$ intersect properly, then
   $(D_1 \cdots D_n) = (D_1 \cdots D_{n-1} \cdot D_n')$.
4. Let $V$ be complete. If $D_1' \sim D_1, \ldots, D_n' \sim D_n$ intersect properly, then the
   intersection number of $D_1, \ldots, D_n$ through linearly equivalent divisors that intersect
   properly (`intersectionNumberOfRepresentatives`) is $(D_1' \cdots D_n')$.

The hypothesis that $k$ is perfect, `_hk`, is the source's standing assumption; nothing else in
the statement refers to it.

Source: [J. S. Milne, *Algebraic Geometry* (Chapter 12, pp. 181–184; Chapter 11, pp. 177 and
179; Definition 7.1, p. 123)][milne2008ag]. The setting, "Fix a nonsingular variety V of
dimension n over a field k, assumed to be perfect", and local equations on a nonsingular variety
are on p. 182; nonsingularity is the Jacobian criterion of p. 177, and completeness is
Definition 7.1, p. 123, which the remark on p. 179 extends to any field. The local intersection
number and "The hypothesis on P implies that this is finite" are on pp. 182–183; proper
intersection, "equivalently, if $|D_1| \cap \ldots \cap |D_n|$ is a finite set", and Lemma 12.6
(additivity) on p. 183, the source referring the proof of Lemma 12.6 to Shafarevich, IV.1.2. The
extension to divisors that are not effective, Lemma 12.7 (invariance under linear equivalence),
with a proof for $n \le 2$ and the general case referred to Shafarevich, IV.1.3, and the
definition through linearly equivalent divisors after Lemma 12.8 are on p. 184. The finiteness in
item 1 and the equivalence of the two forms of proper intersection are stated there without
proof. That the extension agrees with the intersection number of effective divisors (item 2)
follows from the definitions: every choice of signs with a minus sign has the zero divisor in
that slot. The source does not prove that the local intersection number does not depend on
the choice of the local equations, nor that the number of item 4 does not depend on the choice of
the $D_i'$. -/
public theorem_wanted intersectionNumbers_linearEquivalence {k : Type u} [Field k]
    [_hk : PerfectField k] (V : Scheme.{u}) [V.Over (Spec (.of k))] [IsVariety k V]
    [IrreducibleSpace V] [Smooth (V ↘ Spec (.of k))] (n : ℕ) (hdim : topologicalKrullDim V = n) :
    letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (V ↘ Spec (.of k))
    letI : IsReduced V :=
      GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (V ↘ Spec (.of k))
    letI : IsIntegral V := isIntegral_of_irreducibleSpace_of_isReduced V
    (∀ (D : Fin n → AlgebraicCycle V ℤ) (P : V), (∀ i, (D i).IsWeilDivisor) → (∀ i, 0 ≤ D i) →
      IntersectProperlyAt D P →
      (∃ f : Fin n → V.presheaf.stalk P, ∀ i, IsLocalEquation (D i) P (f i)) ∧
      ∀ f : Fin n → V.presheaf.stalk P, (∀ i, IsLocalEquation (D i) P (f i)) →
        letI : Algebra k (V.presheaf.stalk P) :=
          (Scheme.stalkAlgebraMap (V.asOver (Spec (.of k))) P).toAlgebra
        FiniteDimensional k (V.presheaf.stalk P ⧸ Ideal.span (Set.range f)) ∧
          Module.finrank k (V.presheaf.stalk P ⧸ Ideal.span (Set.range f)) =
            localIntersectionNumber k D P) ∧
    (∀ D : Fin n → AlgebraicCycle V ℤ, (∀ i, (D i).IsWeilDivisor) → (∀ i, 0 ≤ D i) →
      (IntersectProperly D ↔ (⋂ i, divisorSupport (D i)).Finite)) ∧
    (∀ i : Fin n, (i : ℕ) + 1 = n →
      ∀ (D : Fin n → AlgebraicCycle V ℤ) (E : AlgebraicCycle V ℤ) (P : V),
        (∀ j, (D j).IsWeilDivisor) → E.IsWeilDivisor → (∀ j, 0 ≤ D j) → 0 ≤ E →
        IntersectProperlyAt D P → IntersectProperlyAt (Function.update D i E) P →
        IntersectProperlyAt (Function.update D i (D i + E)) P ∧
          localIntersectionNumber k (Function.update D i (D i + E)) P =
            localIntersectionNumber k D P + localIntersectionNumber k (Function.update D i E) P) ∧
    (∀ D : Fin n → AlgebraicCycle V ℤ, (∀ i, (D i).IsWeilDivisor) → (∀ i, 0 ≤ D i) →
      IntersectProperly D → intersectionNumber k D = properIntersectionNumber k D) ∧
    (IsProper (V ↘ Spec (.of k)) →
      (∀ i : Fin n, (i : ℕ) + 1 = n →
        ∀ (D : Fin n → AlgebraicCycle V ℤ) (E : AlgebraicCycle V ℤ), (∀ j, (D j).IsWeilDivisor) →
          IsLinearlyEquivalent (D i) E → IntersectProperly D →
          IntersectProperly (Function.update D i E) →
          intersectionNumber k D = intersectionNumber k (Function.update D i E)) ∧
      ∀ D D' : Fin n → AlgebraicCycle V ℤ, (∀ i, (D i).IsWeilDivisor) →
        (∀ i, IsLinearlyEquivalent (D' i) (D i)) → IntersectProperly D' →
        intersectionNumberOfRepresentatives k D = intersectionNumber k D')

end MathlibExt.AlgebraicGeometry.DivisorIntersectionNumbers
