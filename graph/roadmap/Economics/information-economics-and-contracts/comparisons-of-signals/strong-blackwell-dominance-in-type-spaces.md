# Strong Blackwell dominance in type spaces

Let $\Omega$ be a nonempty finite set of states with an interior prior $\mu_0$, meaning $\mu_0(\omega)>0$ for every $\omega$. A *type space* $(T_1 \times T_2, Q)$ consists of nonempty finite sets $T_1, T_2$ and $Q \in \Delta(\Omega \times T_1 \times T_2)$ with marginal $\mu_0$ on $\Omega$; observing component $k$ means learning $t_k$. Probabilities are represented by nonnegative real weights with $\sum_{\omega,t_1,t_2}Q(\omega,t_1,t_2)=1$ and $\sum_{t_1,t_2}Q(\omega,t_1,t_2)=\mu_0(\omega)$. A type space $(T_1 \times T_2 \times T_3, Q')$, with $T_3$ nonempty and finite, *extends* it if every $(\omega, t_1, t_2)$ has the same probability under $Q$ and under the marginal of $Q'$, that is, $\sum_{t_3}Q'(\omega,t_1,t_2,t_3)=Q(\omega,t_1,t_2)$. Component $1$ *strongly Blackwell dominates* component $2$ if, for every extension, observing $(t_1, t_3)$ has at least the value of observing $(t_2, t_3)$ in every decision problem of [signals and their comparisons](signals-as-partitions-and-strengthened-comparisons.md). Here a decision problem is represented by any nonempty set $A\subseteq\mathbb R^\Omega$ of real utility vectors. For finite evidence $E$ with joint weights $w(\omega,e)$, its optimal value is $V(w,A)=\sup_{d:E\to A}\sum_{e\in E}\sum_{\omega\in\Omega}w(\omega,e)d(e)(\omega)$, with the supremum taken in the extended reals; this convention includes unbounded action sets and unattained maxima. In the comparison, $w_1(\omega,(t_1,t_3))=\sum_{t_2}Q'(\omega,t_1,t_2,t_3)$ and $w_2(\omega,(t_2,t_3))=\sum_{t_1}Q'(\omega,t_1,t_2,t_3)$. Then component $1$ strongly Blackwell dominates component $2$ if and only if every $t_1 \in T_1$ satisfies (i) $Q(\omega, t_1) > 0$ for at most one $\omega$, or (ii) $Q(t_1, t_2) > 0$ for at most one $t_2$, where $Q(\omega,t_1)=\sum_{t_2}Q(\omega,t_1,t_2)$ and $Q(t_1,t_2)=\sum_\omega Q(\omega,t_1,t_2)$.

## Expansion

Statement prerequisites:

- [Signals as partitions and strengthened comparisons](signals-as-partitions-and-strengthened-comparisons.md)

## Sources

- B. Brooks, A. Frankel and E. Kamenica, "Comparisons of signals", *American Economic Review* 114(9) (2024), 2981–3006, <https://doi.org/10.1257/aer.20230430>: Section V (p. 2996: type spaces, extensions, and the analog of Theorem 1).
