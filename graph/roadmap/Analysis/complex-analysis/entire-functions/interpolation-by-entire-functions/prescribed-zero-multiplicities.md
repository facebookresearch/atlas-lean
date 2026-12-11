# Entire functions with prescribed zero multiplicities

Let $A\subseteq\mathbb C$ have no finite accumulation point: for each $w\in\mathbb C$ some open disc about $w$ contains no point of $A$ distinct from $w$. Assign a positive integer $m(a)$ to each $a\in A$. There is an entire function $f$ with

$$
\{z\in\mathbb C:f(z)=0\}=A
$$

such that the zero at each $a\in A$ has order exactly $m(a)$. That is, for each such $a$ one can write $f(z)=(z-a)^{m(a)}h_a(z)$ with $h_a$ entire and $h_a(a)\ne0$.

## Depends on

- [Entire functions](../growth-of-entire-functions-along-continua/entire.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the disc isolating $w$ from $A\setminus\{w\}$ uses the usual complex distance.
- [Multiplicity of a root of $f = w$](../tur-n-s-three-value-problem/root-mult.md): the value whose roots are prescribed is zero.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): closed discs in the complex plane are compact.
- [Every infinite subset of a compact space has a limit point](../../../../Topology/compactness/compact-implies-limit-point-compact.md): each closed disc therefore contains only finitely many prescribed points, each with finite multiplicity, in the enumeration used for Theorem 6.2.3.
- [Meromorphic Order At eval](../../cauchy-theory/meromorphic-functions-on-the-riemann-sphere/meromorphic-order-at-eval.md): the finite product of linear factors has the analytic zero orders given by their polynomial multiplicities.
- [Tail of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): the majorant in the construction has a summable geometric tail on each fixed disc.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): applied to the deviations of the factors from one on each fixed disc.
- [Locally uniform limits of holomorphic functions are holomorphic](../../cauchy-theory/locally-uniform-limit-of-holomorphic.md): the partial products have an entire limit.

## Expansion

Attach the simple-zero property and uniform estimate for the primary factors (§6.2, 6.2.1–2, p. 6), and the infinite-product criterion giving locally uniform convergence from locally uniform convergence of the sum of the absolute deviations from one and nonvanishing where no factor vanishes (§6.1, 6.1.6–7, pp. 4–5).

## Sources

- Robert B. Ash and W. P. Novinger, *Complex Variables*, second edition (authors’ 2004 electronic text), chapter 6, opening paragraph, p. 1 (prescription of zero orders and the finite case); §6.2, Theorem 6.2.3 and its proof, pp. 6–7 (entire functions, repetitions and a possible zero at the origin). [Original chapter on Ash’s Illinois faculty site](https://faculty.math.illinois.edu/~r-ash/CV/CV6.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003074244id_/https://faculty.math.illinois.edu/~r-ash/CV/CV6.pdf).
- The same authors, chapter 2, §2.4, Definition 2.4.4, p. 22, for the meaning of order at a zero. [Original chapter](https://faculty.math.illinois.edu/~r-ash/CV/CV2.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003080724id_/https://faculty.math.illinois.edu/~r-ash/CV/CV2.pdf).

## Related topics

- [Weierstrass theorem on prescribed simple zeros](../weierstrass-factorization.md): the case $m(a)=1$ at every prescribed point.
