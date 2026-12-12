# Idiosyncratic signal process

Let $(I, \mathcal I, \lambda)$ be an atomless probability space of agents, $S = \{s_1, \dots, s_K\}$ a finite set of states of nature, and $T^0 = \{q_1, \dots, q_L\}$ a finite set of private signals. Signal profiles form a measurable space $(T, \mathcal T)$ of functions $t : I \to T^0$; for $i \in I$, $t_i = t(i)$ is agent $i$'s signal, $T$ is the product of the set $T_{-i}$ of the restrictions $t_{-i}$ of profiles to $I \setminus \{i\}$ with $T^0$, $\mathcal T$ is the product of a $\sigma$-algebra on $T_{-i}$ with the power set of $T^0$, and $(t_{-i}, t'_i)$ is the profile equal to $t$ off $i$ and to $t'_i$ at $i$. A probability measure $P$ on $S \times T$ gives every state positive probability; $P^T_s$ is the conditional distribution of the signal profile given the state $s$. For each $s \in S$,

$$(I \times T, \mathcal I \boxtimes \mathcal T, \lambda \boxtimes P^T_s)$$

is a [Fubini extension](../../../../Probability/laws-of-large-numbers/exact-law-of-large-numbers-on-fubini-extensions/is-fubini-extension.md) of $(I \times T, \mathcal I \otimes \mathcal T, \lambda \otimes P^T_s)$, with one $\sigma$-algebra $\mathcal I \boxtimes \mathcal T$ for all states.

Let $G^0 = \{g_1, \dots, g_M\}$ be a finite set and $F : I \times T \to G^0$ a process measurable for $\mathcal I \boxtimes \mathcal T$; $F(i, t)$ is agent $i$'s *derived signal* at the profile $t$. The process $F$ is an *idiosyncratic signal process* if:

1. *(negligible influence of private signals)* for $\lambda$-almost every $i \in I$ there is a set $A_i \in \mathcal I$ with $\lambda(A_i) = 1$ such that $F(j, (t_{-i}, t_i)) = F(j, (t_{-i}, t'_i))$ for every $j \in A_i$, every $t \in T$ and every $t'_i \in T^0$;
2. *(conditional independence)* for every state $s \in S$, the process $F$ is essentially pairwise independent on

    $$(I \times T, \mathcal I \boxtimes \mathcal T, \lambda \boxtimes P^T_s).$$

Condition 1 says that misreporting one's own signal changes the derived signals of only a null set of agents. The process $F(i, t) = t_i$ satisfies condition 1 with $A_i = I \setminus \{i\}$, which has $\lambda(A_i) = 1$ because the atomless measure $\lambda$ gives the single point $i$ measure zero.

## Depends on

- [Fubini extension](../../../../Probability/laws-of-large-numbers/exact-law-of-large-numbers-on-fubini-extensions/is-fubini-extension.md)
- [Essential pairwise independence](../../../../Probability/laws-of-large-numbers/exact-law-of-large-numbers-on-fubini-extensions/is-ess-pairwise-indep.md)

## Proof depends on

None.

## Sources

- Y. Sun and N. C. Yannelis, "Perfect competition in asymmetric information economies: compatibility of efficiency and incentives", *Journal of Economic Theory* 134:175–194, 2007, <https://doi.org/10.1016/j.jet.2006.03.001>: Section 2 (agents, states, signals and the conditional Fubini extensions), Section 3.1 (Definitions 2 and 3) and Section 3.2 (Definition 4). Condition 2 is the source's "essentially pairwise independent conditioned on $\tilde s$", which its Appendix (Definition 7) defines exactly as essential pairwise independence on

    $$(I \times T, \mathcal I \boxtimes \mathcal T, \lambda \boxtimes P^T_s)$$

    for each state $s$.
