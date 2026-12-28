# Stationary law of the mutation rate in an origination–fixation model of modifiers

**Model.** Let $N\ge1$ and $K\ge1$ be integers. A monomorphic haploid population of size $N$ has one of the mutation rates $0<u_0<u_1<\dots<u_K$, and $f_k>0$ is the fitness of its members when the rate is $u_k$. A modifier mutation changes the rate from $u_k$ to a neighboring value: to $u_{k+1}$ with probability $\nu_+>0$ per birth, and to $u_{k-1}$ with probability $\nu_->0$ per birth. The new modifier is fixed or lost before the next one arises, and its probability of fixation is that of a single mutant in the [Moran process](../../../population-genetics/moran-model/moran-fixation.md),

$$
\varphi(\rho)=\frac{1-\rho^{-1}}{1-\rho^{-N}}\quad(\rho\ne1),\qquad \varphi(1)=\frac1N,
$$

where $\rho$ is its fitness relative to the resident. So the state $k$ is a continuous-time Markov chain on $\{0,\dots,K\}$ with the rates

$$
q(k,k+1)=N\nu_+\,\varphi(f_{k+1}/f_k),\qquad q(k,k-1)=N\nu_-\,\varphi(f_{k-1}/f_k),
$$

and all other jump rates zero.

**Theorem.** Put $\beta=\nu_+/\nu_-$. The chain satisfies [detailed balance](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/is-detailed-balance.md) with

$$
\pi(k)=\frac{\beta^k f_k^{\,N-1}}{\sum_{j=0}^K\beta^jf_j^{\,N-1}},
$$

and $\pi$ is its only stationary probability vector.

For $\nu_+=\nu_-$ this is a case of the [reversible origination–fixation rate model](../../fixation-flux-weak-mutation-chain-is-reversible.md).

## Depends on

- [Moran fixation probability](../../../population-genetics/moran-model/moran-fixation.md)
- [Detailed balance for a real matrix](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/is-detailed-balance.md)
- [Rate matrix on a finite state space](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)

## Proof depends on

- [Reversibility of the Moran origination–fixation rate model](../../fixation-flux-weak-mutation-chain-is-reversible.md): the identity $\varphi(\rho)/\varphi(1/\rho)=\rho^{N-1}$
- [Invariance of a row vector in detailed balance with the generator](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/vec-mul-eq-zero.md)
- [Proportionality of invariant rows to the in-tree weights of an irreducible rate matrix](../../../systems-biology/stochastic-mass-action-metabolic-control-and-flu/eq-smul-tree-weight-of-vec-mul-eq-zero.md): uniqueness
- [Irreducible rate matrix](../../../systems-biology/stochastic-mass-action-metabolic-control-and-flu/is-irreducible.md): the condition for uniqueness

## Expansion

First find the passages of the cited articles that concern models of the evolution of the mutation rate by modifiers, and give their locators. The proof checks detailed balance on neighboring states.

## Sources

- M. Lynch, Evolution of the mutation rate, *Trends Genet.* 26 (2010), 345–352, <https://doi.org/10.1016/j.tig.2010.05.003> (not read; unverified), for the question.
- G. Sella and A. E. Hirsh, "The application of statistical physics to evolutionary biology", Proceedings of the National Academy of Sciences USA 102 (2005), 9541–9546, <https://doi.org/10.1073/pnas.0501865102> (not read; unverified), for origination–fixation models with a stationary law of this kind.
- The model with modifiers and the theorem are derived here.
