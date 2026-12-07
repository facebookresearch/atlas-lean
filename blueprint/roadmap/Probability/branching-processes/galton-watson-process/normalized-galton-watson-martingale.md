# Normalized Galton–Watson martingale

Let the [labelled Galton–Watson tree](ulam-harris-labelled-galton-watson-trees-and-pro.md)
start from one root and have offspring law $\nu$ on $\mathbb N$, with
[mean offspring number](mean.md) $0<m<\infty$. Write $Z_n$ for the size of
generation $n$ and $\mathcal F_n$ for the information in the tree through that
generation. Then $\mathbb E Z_n=m^n$ and $W_n=Z_n/m^n$ is a nonnegative
martingale with respect to $(\mathcal F_n)$. It converges almost surely to a
finite nonnegative limit $W$.

If $q$ is the [extinction probability](extinction-prob.md), then
$\mathbb P(W=0)\in\{q,1\}$, including the case in which every individual has
exactly one child. The [second-moment result](second-moments-of-the-galton-watson-martingale.md)
gives the variance and $L^2$ limit under the additional supercritical and
finite-variance hypotheses.

## Depends on

- [Labelled Galton–Watson tree and generation counts](ulam-harris-labelled-galton-watson-trees-and-pro.md)
- [Mean offspring number](mean.md)
- [Extinction probability](extinction-prob.md)

## Proof depends on

- [Martingale almost-sure convergence](../../martingales/martingale-convergence-theorems/exists-ae-tendsto-of-pos-part-bdd-2.md)
- [Extinction probability as the least fixed point](is-least-extinction-prob.md)
- [Galton–Watson extinction criterion](extinction-prob-eq-one-iff.md)

## Expansion

Conditional on $\mathcal F_n$, the next generation is the sum of $Z_n$
independent offspring counts of mean $m$. Thus
$\mathbb E[Z_{n+1}\mid\mathcal F_n]=mZ_n$, first as a conditional expectation
of a nonnegative random variable. Taking expectations and using $Z_0=1$
gives $\mathbb E Z_n=m^n$ by induction. In particular, the generation sizes
are integrable, and division by $m^{n+1}$ gives the martingale identity.
Nonnegative martingale convergence applies since $\mathbb E W_n=1$.

Write $L$ for the root's offspring count and $f(s)=\mathbb E[s^L]$ for its
probability generating function, with $s^0=1$. Conditional on $L=k$, the
$k$ descendant trees have independent normalized limits $W_1,\dots,W_k$
with the same law as $W$. For each such $k$, taking the limit in the finite
sum of descendant generation sizes gives
$W=m^{-1}\sum_{i=1}^{k}W_i$, with the empty sum equal to zero. Since these
limits are nonnegative, $r=\mathbb P(W=0)$ satisfies $r=f(r)$. Extinction
forces $W=0$, so $r\ge q$.

If $\nu=\delta_1$, then $W=1$ and $q=0$. Otherwise, for $m\le1$ the
extinction criterion gives $q=1$. For $m>1$ there is positive offspring
mass above one, so $f(s)-s$ is strictly convex on $[0,1]$. Its zeros in
$[q,1]$ are exactly $q$ and $1$: both endpoints are fixed points, and
strict convexity rules out an interior zero. This proves the dichotomy.

## Sources

- R. Lyons and Y. Peres, *Probability on Trees and Networks*, corrected edition of August 19, 2026, <https://rdlyons.pages.iu.edu/prbtree/book.pdf>, Section 5.1, equation (5.1), Propositions 5.4–5.5 and Corollary 5.7 (pp. 134–137). The fixed-point argument is given explicitly above.
