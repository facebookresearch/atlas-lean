# Finite and entrance transition probabilities for the mutation line-count process

Let $\theta>0$, put $\lambda_k=k(k+\theta-1)/2$ for $k\ge1$ and
$\lambda_0=0$, and let $B$ be the pure-death chain that jumps $k\to k-1$
at rate $\lambda_k$, with zero absorbing. Write
$\rho_k(t)=e^{-\lambda_kt}$,
$a_{(m)}=\prod_{r=0}^{m-1}(a+r)$ and
$a_{[m]}=\prod_{r=0}^{m-1}(a-r)$ for integers $m\ge0$, with empty products one.
For integers $i\ge1$, $1\le j\le i$, and $t\ge0$,

$$p^\theta_{ij}(t)=\mathbb P_i(B_t=j)
 =\sum_{k=j}^{i}\rho_k(t)
 \frac{(-1)^{k-j}(2k+\theta-1)(j+\theta)_{(k-1)}i_{[k]}}
 {j!(k-j)!(i+\theta)_{(k)}}.$$

The zero-state probability, including its constant term, is

$$p^\theta_{i0}(t)=1+\sum_{k=1}^{i}\rho_k(t)
 \frac{(-1)^k(2k+\theta-1)\theta_{(k-1)}i_{[k]}}
 {k!(i+\theta)_{(k)}}.$$

Use $p^\theta_{00}(t)=1$, $p^\theta_{ij}(t)=0$ for $j>i$.
These are nonnegative and each finite row sums to one; at $t=0$ the row is
the point mass at $i$.

There is an entrance process from infinity. For $t>0$ it is finite almost
surely, with probabilities

$$q^\theta_j(t)=\sum_{k=j}^\infty\rho_k(t)
 \frac{(-1)^{k-j}(2k+\theta-1)(j+\theta)_{(k-1)}}{j!(k-j)!},\quad j\ge1,$$

$$q^\theta_0(t)=1+\sum_{k=1}^\infty\rho_k(t)
 \frac{(-1)^k(2k+\theta-1)\theta_{(k-1)}}{k!}.$$

Each displayed infinite series is absolutely convergent for fixed $t>0$.
The $q_j^\theta(t)$ are nonnegative and sum to one. The process tends to
infinity as $t\downarrow0$ and is absorbed at zero in finite time almost
surely. No probability distribution on the finite states at $t=0$ is
claimed for the entrance law.

For the boundary comparison $\theta=0$, the positive-state finite formula
reduces to [the neutral Tavaré formula](../../../../coalescent-theory/ancestral-lineage-counting-and-tavar-s-formula/tavare-prob.md)
for $1\le j\le i$. In that case a nonempty chain stops at one rather than
zero; the positive-$\theta$ assertion about absorption at zero does not apply.

## Depends on

- [Rate matrix](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path of a continuous-time Markov chain](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Neutral Tavaré formula, for the boundary comparison](../../../../coalescent-theory/ancestral-lineage-counting-and-tavar-s-formula/tavare-prob.md)

## Proof depends on

- [Jump-and-holding-time construction of a minimal CTMC](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/jump-and-holding-time-construction-for-minimal-ctmcs.md)
- [Exponential Law](../../../../../Probability/stochastic-processes/coalescence-and-consensus-limit-laws/exponential-law.md)
- [Coordinates of a product of probability spaces are independent](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md)
- [I Indep bi Sup of pairwise disjoint](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md)
- [The memoryless property characterizes the exponential law](../../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md)
- [Occupancy probability of a phase](../../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-sum-le-lt-sum-eq-hypoexp-occupan.md)
- [Sums of independent exponential variables with distinct rates are hypoexponential](../../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/has-law-sum-hypoexp-measure.md)
- [Moment generating function of the exponential distribution](../../../../../Probability/random-walks/gumbel-limit-of-the-maximal-segment-score/mgf-id-exp-measure.md)
- [The integral of a product of independent functions](../../../../../Probability/foundations/independence-and-zero-one-laws/the-integral-of-a-product-of-independent-functio/the-integral-of-a-product-of-independent-functio.md)
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Partial fractions in an algebra where the factors are invertible](../../../../../Algebra/polynomials/partial-fraction-decomposition/partial-fractions-in-an-algebra.md)
- [Uniqueness from a one-sided Laplace transform on a real ray](../../../../../Analysis/harmonic-analysis/integral-transforms/uniqueness-of-laplace-and-mellin-transforms/uniqueness-on-a-real-laplace-ray.md)
- [Tavaré's formula](../../../../coalescent-theory/ancestral-lineage-counting-and-tavar-s-formula/exp-block-counting-generator-apply.md)
- [Mean of an exponentially distributed random variable](../../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-eq-inv-of-exp-measure.md)
- [Monotone convergence theorem](../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [The ratio test for an absolute value](../../../../../Analysis/sequences-and-series/convergence/convergence-tests/a-geometric-ratio-bound-gives-cauchy-partial-sum/the-ratio-test-for-an-absolute-value.md)
- [Counting-measure integrals are unordered sums](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/nonnegative-integration-against-counting-measure/counting-measure-integrals-are-unordered-sums.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- S. Tavaré, "Line-of-descent and genealogical processes, and their applications in population genetics models", Theoretical Population Biology 26 (1984), 119–164, <https://doi.org/10.1016/0040-5809(84)90027-3>, (4.7), Sections 5.1–5.2, equations (5.1)–(5.7), and Appendix I. Equation (5.2) is the positive-state finite formula, (5.3) its zero-state case, and (5.5) the entrance formula.
