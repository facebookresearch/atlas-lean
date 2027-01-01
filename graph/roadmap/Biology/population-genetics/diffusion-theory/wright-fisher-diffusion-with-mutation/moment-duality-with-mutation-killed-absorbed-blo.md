# Moment duality for the Wright-Fisher diffusion with two-way mutation

Let $\theta_1,\theta_2\ge0$, and let $X$ solve the
[selection-mutation martingale problem](two-way-mutation-and-selection-wright-fisher-mar.md)
with $\alpha=0$ and $X_0=x\in[0,1]$ almost surely. For an integer $n\ge0$,
let $N$ be the finite-state continuous-time chain on
$\{0,\ldots,n\}\cup\{\dagger\}$, started at $n$, with rates from $k\ge1$

$$k\to k-1:\quad a_k=\tfrac12 k(k-1+\theta_1),\qquad
 k\to\dagger:\quad b_k=\tfrac12 k\theta_2,$$

and absorbing $0$ and $\dagger$. Define
$h_x(k)=x^k$ for $k\ge0$, including $h_x(0)=1$ even when $x=0$, and
$h_x(\dagger)=0$. Then for every $t\ge0$,

$$\mathbb E[X_t^n]=\mathbb E_n[h_x(N_t)].$$

For $n\ge1$ the generator identity is

$$L_{0,\theta}(x^n)=a_n(x^{n-1}-x^n)-b_nx^n.$$

For $n=0$ use $L1=0$ separately; no negative exponent at $x=0$ is used.
For $n=1$, this is $(\theta_1-(\theta_1+\theta_2)x)/2$.
Writing $\theta=\theta_1+\theta_2$, the first moment is consequently

$$\mathbb E X_t=
 \begin{cases}
 \theta_1/\theta+(x-\theta_1/\theta)e^{-\theta t/2},&\theta>0,\\
 x,&\theta=0.
 \end{cases}$$

When both mutation rates vanish, the nonempty states evolve as Kingman's
block count. The state zero remains the separate empty-sample convention.

## Depends on

- [Martingale problem with selection and mutation](two-way-mutation-and-selection-wright-fisher-mar.md)
- [Generator with selection and mutation](../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator.md)
- [Rate matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Law of the driving step sequence](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Path of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Generator of Kingman's block-counting process](../../../coalescent-theory/ancestral-lineage-counting-and-tavar-s-formula/block-counting-generator.md)

## Proof depends on

- [Generator with two-way mutation](mutation-generator.md)
- [Without selection the generator is the mutation generator](../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator-zero-left.md)
- [Mutation generator applied to the allele frequency](mutation-generator-id.md)
- [The mutation generator on monomials](mutation-generator-on-monomials.md)
- [Martingales indexed by a preordered set](../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Integrals of conditional expectations over conditioning events](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Dominated convergence along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Non-explosion of finite chains](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ae-tendsto-ctmc-jump-time.md)
- [Measurability of the chain state at a fixed time](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/measurable-ctmc-path.md)
- [Transition semigroup of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Transition probabilities of the constructed chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-eq.md)
- [Transition function at time zero](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-zero.md)
- [Kolmogorov backward equation](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/has-deriv-at-ctmc-transition-backward.md)
- [Uniqueness for scalar linear equations](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md)

## Sources

- S. Tavaré, "Line-of-descent and genealogical processes, and their applications in population genetics models", Theoretical Population Biology 26 (1984), 119–164, <https://doi.org/10.1016/0040-5809(84)90027-3>, Section 4, (4.7); Section 7.5, (7.20)–(7.21), for mutation towards the counted allele, and (7.24)–(7.25), for mutation away (not read; unverified). The simultaneous two-way killed dual is derived here; the source states only the one-way cases.
