# Interlacing for a Herglotz series with locally finite real poles

Let $S\subset\mathbb R$ have only finitely many points in each bounded interval, and assign a mass $m_s>0$ to each $s\in S$, with $\sum_{s\in S}m_s/(1+s^2)<\infty$. For $a\in\mathbb R$, $b\ge0$, put

$$
F(z)=a+bz+\sum_{s\in S}m_s\left(\frac1{s-z}-\frac{s}{1+s^2}\right).
$$

This series defines a meromorphic function on the plane with simple poles precisely at $S$, of residue $-m_s$ at $s$. Unless $F$ is constant, all its zeros are real and simple. Each open interval between two successive poles contains exactly one zero. If a first or last pole exists, its exterior interval contains at most one zero: to the left of the first pole a zero occurs exactly when $\lim_{x\to-\infty}F(x)<0$, and to the right of the last exactly when $\lim_{x\to+\infty}F(x)>0$ (extended-real limits). No finite total mass is required. With no atoms, that is with $S$ empty, $F=a+bz$; this includes the zero function, for which simplicity of zeros is not asserted.

## Depends on

- [Meromorphic function on a region](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-function-on-a-region.md)
- [Isolated singularity, removable singularity, pole and essential singularity](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/isolated-singularity-and-its-types.md)
- [Residue of a function at a point](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md)
- [Principal part with finitely many coefficients](principal-part.md)
- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [A Herglotz series with positive masses, locally finite real poles and summable $m_s/(1+s^2)$ converges locally normally off its poles and is differentiated termwise](termwise-derivative-of-a-locally-finite-herglotz-series.md), for convergence, holomorphy off $S$ and the formula for $F'$.
- [Imaginary part of a Herglotz series with positive masses, locally finite real poles and summable $m_s/(1+s^2)$](imaginary-part-of-a-locally-finite-herglotz-series.md), for the reality of $F$ on the real axis and the absence of nonreal zeros.
- [A Herglotz series with positive masses, locally finite real poles and summable $m_s/(1+s^2)$ tends to $+\infty$ left of each pole and to $-\infty$ right of it](one-sided-limits-of-a-locally-finite-herglotz-series-at-a-pole.md), for the sign change across each pole and the limit $(z-s)F(z)\to-m_s\neq0$.
- [Residue at a simple pole as a limit](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/residue-at-a-simple-pole.md): $(z-s)F(z)$ extends holomorphically across $s$ with value $-m_s\neq0$, so $F$ has a simple pole at $s$ with residue $-m_s$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md), with $\mathbb R$ and $\mathbb C$ as the two fields, for the real derivative $F'(x)$ of the restriction of $F$ to the intervals of $\mathbb R\setminus S$.
- [Monotone families converge to their bounded supremum](../../../../Topology/ordered-topological-spaces/bounded-monotone-families-converge-to-their-supr/monotone-families-converge-to-their-bounded-supr.md), in the extended real line with the right exterior interval as index set, for the limit of the increasing function $F$ as $x\to+\infty$.
- [Convergence of an order-reversing map to a greatest lower bound](../../../../Topology/ordered-topological-spaces/tendsto-at-top-is-glb.md), in the extended real line, applied to $u\mapsto F(-u)$ on the reflected left exterior interval, for the limit of $F$ as $x\to-\infty$.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Expansion

- Settle the four new lemma pages, which are own results whose derivations are given with the change that adds them: the three linked under `## Proof depends on`, and [Tail bound for the Herglotz kernel $1/(s-z)-s/(1+s^2)$ when $|z|\le R$ and $|s|\ge2R+1$](herglotz-kernel-tail-bound.md), which the convergence lemma uses.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), AMS Graduate Studies in Mathematics 157 (2014), §3.4. The form of $F$, with the term $s/(1+s^2)$ in each summand and the condition $\sum_{s\in S}m_s/(1+s^2)<\infty$, follows the representation in Theorem 3.20, p. 121, taken for a measure with mass $m_s$ at each point $s$ of $S$. Theorem 3.20, (3.94)–(3.97), p. 121, gives the representation, integrability condition, holomorphy off the support and formulas for the imaginary part and derivative. Problem 3.28, p. 128, states the simplicity and interlacing of real zeros and poles for isolated point masses.

The main result here is the residue at each support point and the test for an exterior zero from the limit at infinity. The main result is derived here.
