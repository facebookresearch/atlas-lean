# Generic uniqueness of the equilibrium network

Consider the [economies with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md) that share all primitives except the technology shifters. The shifters are the vectors $A_i(S_i) \in \mathbb{R}^\ell$, one for each industry $i$ and each supplier set $S_i \subseteq N$. Collect them into a parameter vector

$$A = \bigl(A_i(S_i)\bigr)_{i \in N,\ S_i \subseteq N} \in \mathbb{R}^{n \times \ell \times 2^n},$$

and let $\mathcal P$ be the set of parameter vectors for which the economy satisfies Assumptions 1 and 2.

Let $\mathcal A$ be the set of $A \in \mathcal P$ for which the economy with shifters $A$ has two equilibria with distinct networks $S^* \ne S^{**}$. The equilibrium network is *generically unique* if $\mathcal A$ has Lebesgue measure zero in $\mathbb{R}^{n \times \ell \times 2^n}$.

The equilibrium quantities $C^*$, $L^*$, $X^*$ and $Y^*$ are generically unique in the same sense: the set of $A$ with two equilibria whose quantities differ has measure zero.

## Depends on

- [Economy with endogenous choice of suppliers](economy-with-endogenous-choice-of-suppliers.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 3.2, Definition 2 and the paragraph before it (shifters indexed by the supplier sets from $\emptyset$ to $N$, Lebesgue measure on their space), p. 43.
