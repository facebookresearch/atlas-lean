# Stability of the scaled trace generator under rare exits

Let $Q_0$ be a rate matrix on a finite set $R\sqcup T$ with $R\ne\varnothing$.
Its rows on $R$ vanish, and from each $y\in T$ the $Q_0$-chain hits $R$ almost surely.
Let $Q_1$ be a real matrix on the same set with zero row sums. For some
$\varepsilon_1>0$, suppose $Q(\varepsilon)=Q_0+\varepsilon Q_1$ is a rate matrix
for every $0<\varepsilon\le\varepsilon_1$. The coefficient $Q_1$ need not be
a rate matrix: its rows on $T$ may have negative off-diagonal entries. A pair
of set subscripts identifies the row and column blocks, respectively.

There is an $\varepsilon_0\in(0,\varepsilon_1]$ such that for
$0\le\varepsilon\le\varepsilon_0$ the inverse $B_\varepsilon=(-Q(\varepsilon)_{TT})^{-1}$
exists. In general one cannot take $\varepsilon_0=\varepsilon_1$. For the
$Q(\varepsilon)$-chain, the mean time $m_\varepsilon(y)$ to hit $R$ from $y\in T$
is the row sum of $B_\varepsilon$ at $y$.
These means are uniformly bounded over this interval and all $y\in T$, and
$m_\varepsilon(y)\to m_0(y)$ as $\varepsilon\downarrow0$.

Let $S_\varepsilon$ be the generator of the occupation-time trace on $R$ and let
$A=B_0Q_{0,TR}$ be the absorption probabilities for $Q_0$. For
$0<\varepsilon\le\varepsilon_0$,

$$\frac{S_\varepsilon}{\varepsilon}
= Q_{1,RR}+Q_{1,RT}(-Q_{0,TT}-\varepsilon Q_{1,TT})^{-1}
  (Q_{0,TR}+\varepsilon Q_{1,TR}).$$

There is a finite constant $K\ge 0$ such that throughout this range

$$\max_{g,h\in R}\left|\frac{S_\varepsilon(g,h)}{\varepsilon}-\bar q(g,h)\right|
\le K\varepsilon,\qquad \bar q=Q_{1,RR}+Q_{1,RT}A.$$

As $\varepsilon\downarrow0$, $S_\varepsilon/\varepsilon$ converges entrywise to
$\bar q$, a rate matrix independent of the rows of $Q_1$ on $T$. For distinct
$g,h\in R$ its rates are

$$\bar q(g,h)=Q_1(g,h)+\sum_{y\in T}Q_1(g,y)A(y,h),$$

and each diagonal entry is minus the sum of the other entries in its row.
If $T=\varnothing$, there are no entrance times to bound and
$S_\varepsilon/\varepsilon=\bar q=Q_{1,RR}$ for the whole positive range up to $\varepsilon_1$.

## Depends on

- [First entrance into a set of a finite continuous-time chain](first-entrance.md)
- [Schur-complement generator of an occupation-time trace](trace-generator.md)
- [Rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Hitting time](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md)

## Proof depends on

- [Derivative of the inverse along a matrix curve](../../../../LinearAlgebra/determinants-and-matrix-identities/derivatives-of-determinants/has-deriv-at-nonsing-inv-curve.md)

## Expansion

Distinguish the interval of valid rate matrices from the interval of invertible
transient blocks. Require a bound for all matrix entries with a single constant,
including diagonal entries and direct transitions inside $R$.

## Sources

- Derived here. The rate and time conventions are those of ATLAS
  `ProbabilityTheory.IsRateMatrix` and `ProbabilityTheory.ctmcHittingTime`.
