
# Maximal irreducibility measures exist

Let $\Phi$ be a Markov chain on $(\mathsf X, \mathcal B(\mathsf X))$, with the notation of [the definitions](irreducibility-petite-sets-and-aperiodicity.md). If $\Phi$ is $\varphi$-irreducible for some nonzero measure $\varphi$, then there is a probability measure $\psi$ on $\mathcal B(\mathsf X)$ such that:

1. $\Phi$ is $\psi$-irreducible;
2. for every nonzero measure $\varphi'$, the chain $\Phi$ is $\varphi'$-irreducible if and only if $\varphi'$ is absolutely continuous with respect to $\psi$;
3. if $\psi(A) = 0$, then $\psi\{y : L(y, A) > 0\} = 0$.

## Depends on

- [Irreducibility, petite sets and aperiodicity](irreducibility-petite-sets-and-aperiodicity.md)

## Proof depends on

The proof is not yet broken down into graph pages; it needs:

- the construction of $\psi$ as a probability measure equivalent to $\int \varphi'(dy)\, K_{a_{1/2}}(y, \cdot)$ for a finite irreducibility measure $\varphi'$, where $K_{a_{1/2}} = \sum_{n \ge 0} 2^{-(n+1)} P^n$, and the verification of items 1–3 (proof obligation).

## Sources
- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, Springer-Verlag, London, 1993, <https://doi.org/10.1007/978-1-4471-3267-7> (version read: the authors' online edition compiled September 2005, <http://probability.ca/MT>; the second edition, Cambridge University Press, 2009, was not read): Section 4.2, Proposition 4.2.2, items (i)–(iii).
