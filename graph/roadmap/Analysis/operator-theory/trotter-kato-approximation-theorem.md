# Trotter–Kato approximation theorem

Let $L$ be a real Banach space, let $(T_n(t))_{t\ge0}$, $n\ge1$, and $(T(t))_{t\ge0}$ be [strongly continuous contraction semigroups](strongly-continuous-contraction-semigroups.md) on $L$ with generators $A_n$ and $A$, and let $D$ be a core for $A$. Then the following are equivalent:

1. for every $f\in L$ and every $t_0\ge0$, $\sup_{0\le t\le t_0}\lVert T_n(t)f-T(t)f\rVert\to0$;
2. for every $f\in D$ there are $f_n\in\mathcal D(A_n)$ with $f_n\to f$ and $A_nf_n\to Af$;
3. for some $\lambda>0$, the resolvents $(\lambda I-A_n)^{-1}$ converge strongly to $(\lambda I-A)^{-1}$, that is, in norm on each fixed $g\in L$;
4. the strong convergence in 3 holds for every $\lambda>0$.

In discrete time, keep $L$, $T$, $A$ and $D$ as above. Let $V_n:L\to L$ be bounded linear maps with $\lVert V_n\rVert\le 1$ and let $a_n$ be positive real numbers tending to infinity. Conditions 1 and 2 are again equivalent when the approximating semigroups and their generators are replaced by

$$
T_n(t)=V_n^{\lfloor a_n t\rfloor},\qquad A_n=a_n(V_n-I),\qquad \mathcal D(A_n)=L.
$$

Here $I$ is the identity on $L$, $V_n^0=I$, and only the limiting family $T$ is required to be a strongly continuous contraction semigroup in the discrete case.

## Depends on

- [Strongly continuous contraction semigroups, generators and cores](strongly-continuous-contraction-semigroups.md)
- [Strong convergence of bounded operators](bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/strong-convergence-of-operators.md)
- [Bounded linear operators and their operator norm](bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Natural-valued floor](../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)

## Proof depends on

- [Range criterion for a core of a semigroup generator](core-criterion-for-semigroup-generators.md)
- [Hille–Yosida necessity: resolvent bounds and the Laplace transform formula](../../Probability/markov-chains/markov-processes-from-transition-semigroups/necessity-half-of-hille-yosida-generators-of-con.md)
- [Integrability of a decaying exponential on a half-line](../real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integrability-of-a-decaying-exponential-on-a-half-line.md)
- [Dominated convergence for vector-valued integrals](../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Strong convergence of the scaled resolvent and Yosida approximations](../../Probability/markov-chains/markov-processes-from-transition-semigroups/strong-convergence-of-yosida-approximations.md)
- [Contraction and comparison estimates for the Yosida semigroups](../../Probability/markov-chains/markov-processes-from-transition-semigroups/contractive-semigroup-limit-of-yosida-approximations.md)
- [Hille–Yosida generation and uniqueness of the limiting semigroup](../../Probability/markov-chains/markov-processes-from-transition-semigroups/hille-yosida-contraction-generation.md)
- [Exponential series and group law for a bounded operator](bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/exponential-of-a-bounded-operator-is-a-uniformly-continuous-group.md)
- [Weierstrass M-test for uniform convergence](../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)
- [Generator of an exponential semigroup](../partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/has-generator-at-exp.md)
- [Exponential product formula for commuting operators](../operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/trotter-product-of-commute.md)
- [Finiteness of the second moment of a Poisson variable](../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/moments-kernels-and-identifiability-of-the-poiss/integrable-nat-cast-sq-poisson-measure.md)
- [Variance of the Poisson distribution](../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/moments-kernels-and-identifiability-of-the-poiss/variance-nat-cast-poisson-measure.md)
- [Chebyshev's inequality](../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Uniform continuity on compact spaces](../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, <https://doi.org/10.1002/9780470316658>, Chapter 1, Section 6.
- A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*, Springer, 1983, Chapter 3.
