# Positive recurrence and convergence of the ancestral selection graph line count

Let $\sigma>0$ and restrict the [non-explosive ASG line count](realized-asg-line-counting-process-countable-ctm.md) to its closed positive class $\{1,2,\ldots\}$. Its [stationary weights](asg-stationary.md) are

$$\pi_n^\sigma=\frac{(2\sigma)^n}{n!\,(e^{2\sigma}-1)},\qquad n\ge1.$$

This is a Poisson distribution of parameter $2\sigma$ conditioned to be positive. The chain is positive recurrent, this is its unique stationary law on the positive class, and its law converges to it in normalized total variation from each finite starting state $n\ge1$. The absorbing state zero of the extended chain is excluded from this uniqueness claim.

Here $d_{\mathrm{TV}}(\nu,\eta)=\sup_B|\nu(B)-\eta(B)|$ for probability laws $\nu,\eta$, with the supremum over all subsets of the positive class. On the extended state space, $\delta_0$ is another stationary law.

## Neutral boundary

At $\sigma=0$, the same line-count construction has only deaths and, from $n\ge1$, reaches one after finitely many jumps almost surely. The [defined neutral stationary law](asg-stationary.md) is $\delta_1$. For $\sigma\downarrow0$,

$$d_{\mathrm{TV}}(\pi^\sigma,\delta_1)=1-\pi_1^\sigma=1-\frac{2\sigma}{e^{2\sigma}-1}\longrightarrow0.$$

This is convergence of the stationary laws, distinct from the long-time convergence at a fixed positive selection coefficient. The zero-line extension remains at zero even in the neutral case.

## Depends on

- [The ancestral selection graph line count as a non-explosive chain](realized-asg-line-counting-process-countable-ctm.md)
- [Stationary law of the ancestral selection graph line counts](asg-stationary.md)
- [Total variation distance between finite measures](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [The ancestral selection graph line count as a non-explosive chain](realized-asg-line-counting-process-countable-ctm.md)
- [Global balance of the ancestral selection graph chain](asg-stationary-global-balance.md)
- [Stationary weights under selection are nonnegative](asg-stationary-nonneg.md)
- [Stationary weights under selection sum to one](has-sum-asg-stationary.md)
- [Invariant laws and positive recurrence for countable continuous-time chains](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/positive-recurrence-and-invariance-for-countable-ctmcs.md)
- [Total-variation convergence to equilibrium for countable continuous-time chains](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/total-variation-convergence-for-countable-ctmcs.md)

## Expansion

The two countable-chain pages give the invariant-law and convergence arguments. The ASG-specific results to isolate are irreducibility on the positive class for $\sigma>0$ and the limit as $\sigma\downarrow0$.

## Sources

- M. Birkner, *Stochastic population models*, 2025/26, <https://www.staff.uni-mainz.de/birkner/SPM2526/StochPopModels_25-26.pdf>, Section 3.4.1, for the ASG rates and duality context. Birkner's parameter satisfies $\sigma_B=2\sigma$ here and both mutation rates are zero. The invariant-law and convergence arguments above supply the process-level steps; the Poisson-weight identities are the linked statements.
