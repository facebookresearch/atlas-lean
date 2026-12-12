# Sufficiently thick sequences of random markets

For a market $\tilde\Gamma^n$ of a sequence of [random markets](random-markets-and-regular-sequences.md), with popularities $p^n_c$ and realized student lists, and for $T \in \mathbb R$, let

$$V_T(n) = \Bigl\{c \in C^n : \max_{c' \in C^n} p^n_{c'} / p^n_c \le T,\ \#\{s \in S^n : c \mathrel{P_s} \varnothing\} < q_c\Bigr\}, \qquad Y_T(n) = |V_T(n)|.$$

These are the colleges that are fairly popular ex ante but, ex post, are listed by fewer students than they have seats. The sequence is *sufficiently thick* if some $T$ satisfies

$$\mathbb E[Y_T(n)] \to \infty \qquad \text{as } n \to \infty.$$

The source notes that the condition holds when all student lists are drawn from the uniform distribution, and it gives broader examples in its Appendix A.3.

## Depends on

- [Random markets and regular sequences](random-markets-and-regular-sequences.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Section III, the definition of $V_T(n)$ and Definition 3; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
