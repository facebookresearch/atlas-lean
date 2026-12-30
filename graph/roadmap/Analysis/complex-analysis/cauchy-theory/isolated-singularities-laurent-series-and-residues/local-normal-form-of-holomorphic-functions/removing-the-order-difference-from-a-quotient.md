# Removing the order difference from a quotient

Let $f,g:\mathbb C\to\mathbb C$ be meromorphic at $a\in\mathbb C$ with finite orders $p=\operatorname{ord}_a f$ and $q=\operatorname{ord}_a g$. There are $r>0$ and a nowhere-zero holomorphic function $U$ on $|z-a|<r$ such that for $0<|z-a|<r$,

$$
f(z)\ne0,\qquad g(z)\ne0,\qquad \frac{g(z)}{f(z)}=(z-a)^{q-p}U(z).
$$

If $f(z)=(z-a)^p F(z)$ and $g(z)=(z-a)^q G(z)$ near $a$ off the centre, where $F,G$ are analytic at $a$ with $F(a)G(a)\ne0$, then $U(a)=G(a)/F(a)$. This value is independent of the chosen factors and of the assigned values of $f,g$ at $a$.

## Depends on

- [Clearing a pole by a finite power](../meromorphy-at-a-point/clearing-a-pole-by-a-finite-power.md)
- [Order of a meromorphic function at a point](../isolated-singularities/meromorphic-order-at.md)
- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Order of a meromorphic function as a local factorisation](meromorphic-order-eq-int-iff.md)
- Analyticity on a neighbourhood (Mathlib, `AnalyticAt.eventually_analyticAt`).
- Division at a nonzero denominator (Mathlib, `AnalyticAt.div`).
- [A function analytic at each point of a set is differentiable on it](../../../../calculus-in-normed-spaces/smooth-maps/analytic-on-nhd-differentiable-on.md)
- [Holomorphic functions are continuous](../../cauchy-riemann-equations/holomorphic-implies-continuous.md)

## Expansion

Take one disc on which both factors are holomorphic and nonzero and both factorisations hold off the centre. Compare any two candidate units by continuity at the centre.

## Sources

Derived here. For the analytic operations see Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Analysis/Analytic/ChangeOrigin.lean`, lines 392–394 and `Mathlib/Analysis/Analytic/Constructions.lean`, lines 1128–1130.
