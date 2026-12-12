# Prescribing both zeros and poles of a meromorphic function

Let $U\subseteq\mathbb C$ be a domain. Let $A$ and $B$ be disjoint countable subsets of $U$, neither having a limit point in $U$. Assign a positive integer $n_a$ to each $a\in A$ and a positive integer $m_b$ to each $b\in B$.

There is a meromorphic function on $U$ whose zeros are precisely the points $a\in A$, of orders $n_a$, and whose poles are precisely the points $b\in B$, of orders $m_b$. In particular the function is holomorphic and nonzero at every point of $U\setminus(A\cup B)$.

## Depends on

- [Is Plane Domain](../../../not-yet-classified/hayman-problem694-source-formulation/is-plane-domain.md): the ambient set is open and connected.
- [Every infinite subset of a compact space has a limit point](../../../../Topology/compactness/compact-implies-limit-point-compact.md): a limit point of either prescribed set is a point every neighborhood of which meets that set away from the point itself; the exclusion applies only in $U$.
- [Meromorphic functions in the unit disc](../../geometric-function-theory/collingwood-s-problem-on-asymptotic-values/is-meromorphic-in-disc.md): meromorphicity is local on discs: away from the isolated poles the function is holomorphic.
- [Multiplicity of a root of $f = w$](../../entire-functions/tur-n-s-three-value-problem/root-mult.md): use the multiplicity of $f=0$ at a zero; a pole has order $m$ when the reciprocal extends with a zero of order $m$.

## Proof depends on

- [Local normal form at a zero, meromorphic order](../local-normal-form-of-holomorphic-functions/exists-eq-pow-of-meromorphic-order-at-eq.md): at a prescribed zero of either holomorphic factor, its local coordinate power records the vanishing order. The other factor is nonzero there because $A$ and $B$ are disjoint.
- [Regularity of operator inversion at an isomorphism](../../../calculus-in-normed-spaces/smooth-maps/regularity-of-operator-inversion.md): the reciprocal of a nonvanishing holomorphic factor is holomorphic: identify a nonzero scalar with multiplication on $\mathbb C$, invert, and evaluate at $1$. Thus multiplying a factor by such a reciprocal preserves its order.

## Expansion

Attach the open-plane-set theorem prescribing all zero locations and their positive orders for a holomorphic function (Lebl, *Guide to Cultivating Complex Analysis*, Theorem 8.2.7, pp. 205–207), used separately for the numerator and denominator.

## Related topics

- [Weierstrass theorem on prescribed simple zeros](../../entire-functions/weierstrass-factorization.md): the whole-plane simple-zero prescription is a special case with no poles.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=214), v4.5 (December 9, 2026), Appendix B, Theorem B.36, printed p. 214, for the simultaneous prescription on a plane domain.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=205), v1.10 (November 5, 2026), §8.2, Theorem 8.2.7, pp. 205–207, for holomorphic factors with prescribed zero orders. Applying it twice and taking the quotient is an independent verification of the appendix statement.
