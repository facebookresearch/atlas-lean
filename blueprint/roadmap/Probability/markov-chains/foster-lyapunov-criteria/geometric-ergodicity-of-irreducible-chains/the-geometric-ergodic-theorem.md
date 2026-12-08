
# The geometric ergodic theorem

Let $\Phi$ be a $\psi$-irreducible and aperiodic Markov chain on $(\mathsf X, \mathcal B(\mathsf X))$, with the notation of [the definitions](irreducibility-petite-sets-and-aperiodicity.md). Then the following three conditions are equivalent:

1. $\Phi$ is positive recurrent with invariant probability measure $\pi$, and there are a petite set $C \in \mathcal B^+(\mathsf X)$, constants $\rho_C < 1$ and $M_C < \infty$, and a number $P^\infty(C) > 0$ such that $|P^n(x, C) - P^\infty(C)| \le M_C\, \rho_C^n$ for all $x \in C$ and all $n$;
2. there are a petite set $C$ and $\kappa > 1$ with $\sup_{x \in C} \mathbb E_x\bigl[\kappa^{\tau_C}\bigr] < \infty$;
3. there are a petite set $C$, constants $b < \infty$ and $\beta > 0$, and a function $V \colon \mathsf X \to [1, \infty]$, finite at some point, such that

    $$\Delta V(x) \le -\beta\, V(x) + b\, \mathbf 1_C(x) \qquad (x \in \mathsf X).$$

Moreover, if these conditions hold and $V$ is as in condition 3, then the set $S_V = \{x : V(x) < \infty\}$ is absorbing and full, and there are constants $r > 1$ and $R < \infty$ such that

$$\sum_{n} r^n\, \bigl\| P^n(x, \cdot) - \pi \bigr\|_V \le R\, V(x) \qquad (x \in S_V),$$

where $\| \mu \|_V = \sup_{|g| \le V} |\mu(g)|$ is the $V$-norm of a signed measure $\mu$.

## Depends on

- [Irreducibility, petite sets and aperiodicity](irreducibility-petite-sets-and-aperiodicity.md)

## Proof depends on

The proof is not yet broken down into graph pages; it needs:

- the equivalence of the local geometric rate in condition 1 and the geometric return-time bound in condition 2, through the source's results for chains with an atom and the split chain (proof obligation);
- the equivalence of conditions 2 and 3 through the source's drift criteria for geometric regularity (proof obligation);
- the $V$-norm bound, from geometric regularity (proof obligation).

## Sources
- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, Springer-Verlag, London, 1993, <https://doi.org/10.1007/978-1-4471-3267-7> (version read: the authors' online edition compiled September 2005, <http://probability.ca/MT>; the second edition, Cambridge University Press, 2009, was not read): Chapter 15, Theorem 15.0.1 (Geometric Ergodic Theorem), equations (15.1)–(15.4). The numbering is that of the 2005 online edition.
