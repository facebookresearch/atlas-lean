# Leading monomial approximation as the norm tends to infinity

Let $A$ be a normed ring with identity, not necessarily commutative, whose norm satisfies
$\|xy\|=\|x\|\,\|y\|$ for all $x,y\in A$. Let $p$ be a polynomial over $A$ with
leading coefficient $a$ and degree $d$, taking $a=0$ and $d=0$ for the zero polynomial.
In $p(x)$ the coefficients multiply the powers of $x$ on the left.

For every real $\varepsilon>0$ there is a real $R$ such that for all $x\in A$ with
$\|x\|\ge R$,

$$
\|p(x)-ax^d\|\le \varepsilon\,\|ax^d\|.
$$

This formulation requires no division. If the norm on $A$ is bounded, the condition
on $x$ can be empty.

For a nonzero complex polynomial $p(z)=\sum_{j=0}^d a_jz^j$ with $a_d\ne0$,
the same statement in terms of the ratio to the leading monomial is the limit of a
finite sum of reciprocal powers:

$$
\frac{p(z)}{a_d z^d}
=1+\sum_{k=1}^{d}\frac{a_{d-k}}{a_d z^k}
\longrightarrow 1 \qquad (|z|\to\infty).
$$

The ratio is taken only for $z\ne0$. For $d=0$ the sum is empty.

## Sources

- Mathlib, `Polynomial.isEquivalent_cobounded_leading_monomial` in `Mathlib.Analysis.Polynomial.Basic` (revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, lines 111–120).
- For the ratio formulation, Mathlib, `Asymptotics.isEquivalent_iff_tendsto_one` in `Mathlib.Analysis.Asymptotics.AsymptoticEquivalent` (same revision, lines 213–214).
