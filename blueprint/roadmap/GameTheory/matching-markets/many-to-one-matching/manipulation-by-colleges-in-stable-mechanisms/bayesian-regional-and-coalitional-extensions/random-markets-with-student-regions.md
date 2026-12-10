# Random markets with student regions

A *random market with regions*

$$\tilde\Gamma^n = (C^n, S^n, \succ_{C^n}, k^n, (\mathcal D^n(r))_{r=1}^{R^n})$$

is a [random market](../random-markets-and-regular-sequences.md) in which the students are partitioned into $R^n$ regions, and region $r$ has its own distribution $\mathcal D^n(r) = (p^n_c(r))_{c \in C^n}$ on the colleges, with every $p^n_c(r) > 0$. A student of region $r$ draws her list of $k^n$ colleges as in a random market, but from $\mathcal D^n(r)$, independently of the other students. With $R^n = 1$ this is the random market of the one-region model.

A sequence of such markets is *regular* if it satisfies conditions 1–4 of a [regular sequence](../random-markets-and-regular-sequences.md) and, in addition, $R^n = \bar R$ for every $n$, for some positive integer $\bar R$.

For $T \in \mathbb R$, let

$$V_T(n) = \Bigl\{c \in C^n : \max_{c'} p^n_{c'}(r) / p^n_c(r) \le T \text{ for all } r,\ \#\{s \in S^n : c \mathrel{P_s} \varnothing\} < q_c\Bigr\}, \qquad Y_T(n) = |V_T(n)|.$$

The sequence is *sufficiently thick* if some $T$ satisfies $\mathbb E[Y_T(n)] \to \infty$ as $n \to \infty$. With one region, these are the definitions of [sufficiently thick sequences](../sufficiently-thick-sequences-of-random-markets.md).

## Depends on

- [Random markets and regular sequences](../random-markets-and-regular-sequences.md)
- [Sufficiently thick sequences of random markets](../sufficiently-thick-sequences-of-random-markets.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, online Appendix A.5, the model with heterogeneous student preference distributions, the extended regularity condition, $V_T(n)$, $Y_T(n)$ and Definition 4; read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
