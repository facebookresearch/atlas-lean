# SMC′ matches the two-locus covariance to first order and SMC does not

For $a\in\{\mathrm{SMC},\mathrm{SMC}'\}$, let $X_r$ be the tree height of a pair of sequences in the stationary sequentially Markov coalescent $a$ at genetic distance $r\ge0$. The population size is constant and the coalescence rate per pair is $1$. The stationary law is $\pi=\mathrm{Exp}(1)$, with density $e^{-t}$ for heights $t>0$.

At height $t$, candidate recombinations occur at rate $t$ per unit genetic distance. Write $K_a(t,dv)$ for the law of the next height $v$ at such an event, including self-transitions. For a real Borel function $g$ on $(0,\infty)$, define the formal jump generator wherever the integral converges absolutely by

$$
(L_a g)(t)=t\int (g(v)-g(t))\,K_a(t,dv).
$$

Define $C_a(r)=\operatorname{Cov}(X_0,X_r)$. Then

$$C_{\mathrm{SMC}}(r)=1-r+o(r),\qquad C_{\mathrm{SMC}'}(r)=1-\tfrac23r+o(r)\qquad(r\downarrow0).$$

In the exact two-locus ancestral recombination graph (ARG), start from two linked sequences. Each lineage ancestral at both loci recombines at rate $r/2$ and each pair coalesces at rate $1$. The covariance $C_{\mathrm{ARG}}(r)$ of the coalescence times at the two loci satisfies

$$
C_{\mathrm{ARG}}(r)=\frac{r+18}{r^2+13r+18}=1-\tfrac23r+o(r)\qquad(r\downarrow0).
$$

Only the values and right slopes at zero are compared here. Equality of the full SMC′ and ARG covariance curves, or of their processes, does not follow. McVean and Cardin's Section 4(b) quotes $1/(1+r)$ for SMC under the stated assumption that recombination is concentrated at one point between the sites; its slope is consistent with the generator calculation, but that qualifier is not discarded to assert a full-curve identity here. For physical distance $x\ge0$ and fixed scaled recombination rate $\rho\ge0$ per unit length, $r=\rho x$. The right slopes at $x=0$ are $-\rho$ for SMC and $-2\rho/3$ for both SMC′ and the ARG.

## Depends on

- [Pairwise sequentially Markov coalescents SMC and SMC′](sequentially-markov-coalescent-smc-smc-pairwise.md)
- [Rate matrix of the two-locus coalescent](two-locus-rate.md)

## Proof depends on

- [Covariance of the coalescence times, path form](covariance-coalescence-times.md)
- [Pairwise SMC′ height kernel at a candidate recombination](smc-prime-transition-densities/pairwise-smc-prime-candidate-kernel.md)
- [Finiteness of all moments of the exponential law](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integrable-pow-exp-measure.md)
- [Moments of the exponential law](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-pow-exp-measure.md)
- [Bounded-rate jump Markov process on a compact space by uniformization](../../../Probability/markov-chains/markov-processes-from-transition-semigroups/bounded-rate-jump-markov-process-on-a-compact-sp.md)
- [Predictable quadratic variation of Dynkin martingales for bounded-rate jump processes](../../../Probability/martingales/stopping-times-and-martingale-problems/predictable-quadratic-variation-of-dynkin-martin.md)
- [Optional stopping for right-continuous martingales](../../../Probability/martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [A convex function of a conditional mean](../../../Probability/foundations/conditional-jensen-inequality/a-convex-function-of-a-conditional-mean.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Strongly continuous contraction semigroups, generators and cores](../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md)
- [Integral identities for a strongly continuous semigroup and its generator](../../../Analysis/operator-theory/integral-identities-for-semigroup-generators.md)

## Expansion

- The conditional mean jumps $m_a(t)=\int(v-t)\,K_a(t,dv)$ for $t>0$:

    $$
    m_{\mathrm{SMC}}(t)=1-\frac t2,\qquad
    m_{\mathrm{SMC}'}(t)=\frac14-\frac t4+\frac{3(1-e^{-2t})}{8t}.
    $$

- Dynkin's martingale for the unbounded height function $f(t)=t$ in each stationary process: $X_r-X_0-\int_0^r (L_a f)(X_s)\,ds$ is a square-integrable martingale in the natural filtration.
- The transition semigroup of each process is strongly continuous and contractive on $L^2(\pi)$, and its generator has $f$ in its domain with value $L_a f$.

## Sources

- G. A. T. McVean and N. J. Cardin, "Approximating the coalescent with recombination", Philosophical Transactions of the Royal Society B 360 (2005), 1387–1393, <https://doi.org/10.1098/rstb.2005.1673>, Sections 3 and 4(b), including the concentrated-recombination qualification for $C^*_{ij,ij}$.
- P. Marjoram and J. D. Wall, "Fast \"coalescent\" simulation", BMC Genetics 7 (2006), 16, <https://doi.org/10.1186/1471-2156-7-16>, "The SMC' algorithm". The conditional mean jump, differentiation argument and slope comparison are derived above from the stated kernels.
