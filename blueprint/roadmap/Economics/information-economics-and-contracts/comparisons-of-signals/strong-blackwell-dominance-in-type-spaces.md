# Strong Blackwell dominance in type spaces

Let $\Omega$ be a finite set of states with an interior prior $\mu_0$. A *type space* $(T_1 \times T_2, Q)$ consists of finite sets $T_1, T_2$ and $Q \in \Delta(\Omega \times T_1 \times T_2)$ with marginal $\mu_0$ on $\Omega$; observing component $k$ means learning $t_k$. A type space $(T_1 \times T_2 \times T_3, Q')$ *extends* it if every $(\omega, t_1, t_2)$ has the same probability under $Q$ and under the marginal of $Q'$. Component $1$ *strongly Blackwell dominates* component $2$ if, for every extension, observing $(t_1, t_3)$ has at least the value of observing $(t_2, t_3)$ in every decision problem of [signals and their comparisons](signals-as-partitions-and-strengthened-comparisons.md). Then component $1$ strongly Blackwell dominates component $2$ if and only if every $t_1 \in T_1$ satisfies (i) $Q(\omega, t_1) > 0$ for at most one $\omega$, or (ii) $Q(t_1, t_2) > 0$ for at most one $t_2$.

## Depends on

- [Signals as partitions and strengthened comparisons](signals-as-partitions-and-strengthened-comparisons.md)

## Proof depends on

None.

## Sources

- B. Brooks, A. Frankel and E. Kamenica, "Comparisons of signals", *American Economic Review* 114(9) (2024), 2981–3006, <https://doi.org/10.1257/aer.20230430>: Section V (p. 2996: type spaces, extensions, and the analog of Theorem 1).
