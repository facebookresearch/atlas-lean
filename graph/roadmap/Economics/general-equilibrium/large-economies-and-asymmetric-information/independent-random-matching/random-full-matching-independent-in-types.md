# Random full matching independent in types

Let

$$(I \times \Omega, \mathcal I \boxtimes \mathcal F, \lambda \boxtimes P)$$

be a [Fubini extension](../../../../Probability/laws-of-large-numbers/exact-law-of-large-numbers-on-fubini-extensions/is-fubini-extension.md) of the product of an atomless probability space of agents $(I, \mathcal I, \lambda)$ and a sample space $(\Omega, \mathcal F, P)$. Let $S = \{1, \dots, K\}$ be a finite set of types, $\alpha : I \to S$ an $\mathcal I$-measurable type function, $I_k = \{i \in I : \alpha(i) = k\}$, $p_k = \lambda(I_k)$ and $p = (p_1, \dots, p_K)$.

- A *full matching* is a bijection $\phi : I \to I$ with $\phi(i) \ne i$ and $\phi(\phi(i)) = i$ for every $i \in I$.
- A *random full matching* is a map $\pi : I \times \Omega \to I$ such that $\pi_\omega = \pi(\cdot, \omega)$ is a full matching for every $\omega \in \Omega$, the type process $g = \alpha \circ \pi$ is measurable from $(I \times \Omega, \mathcal I \boxtimes \mathcal F)$ to $S$, and for $\lambda$-almost every $i \in I$ the random variable $g_i$ has distribution $p$: the probability that agent $i$ is matched to an agent of type $k$ is $p_k$.
- A random full matching is *independent in types* if its type process $g$ is essentially pairwise independent.

Theorem 2.4 of the source concerns the existence of such matchings, constructed with a hyperfinite agent space and Loeb measures; this page states no existence result, only the definitions.

## Depends on

- [Fubini extension](../../../../Probability/laws-of-large-numbers/exact-law-of-large-numbers-on-fubini-extensions/is-fubini-extension.md)
- [Essential pairwise independence](../../../../Probability/laws-of-large-numbers/exact-law-of-large-numbers-on-fubini-extensions/is-ess-pairwise-indep.md)

## Proof depends on

None.

## Sources

- D. Duffie and Y. Sun, "Existence of independent random matching", *The Annals of Applied Probability* 17(1):386–419, 2007, <https://doi.org/10.1214/105051606000000673>: Section 2.1 (Definitions 2.1 and 2.2 and footnote 8) and Section 2.2 (Definition 2.3 and Theorem 2.4).
