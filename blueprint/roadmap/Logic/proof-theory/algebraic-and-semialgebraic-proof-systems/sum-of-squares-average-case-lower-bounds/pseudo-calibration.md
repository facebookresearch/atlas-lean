# Pseudo-calibration

The truncated pseudo-calibrated planted clique moments have the Fourier coefficients of the planted law on every retained term and zero beyond the vertex cutoff, so their average over $G(n, 1/2)$ fools every test whose terms satisfy the degree bound and the cutoff.

Let the edge characters $\chi_T$, the monomials $x_S$ with $|S| \le d$, the null average over $G(n, 1/2)$, the planted expectation over $G(n, 1/2, \omega)$, the truncated coefficients, the moments $\tilde{\mathbb{E}}_G[x_S]$ and the linear pseudo-expectation be as in [character](character.md), [monomial](monomial.md), [null mean](null-mean.md), [planted mean](planted-mean.md), [truncated coefficient](truncated-coefficient.md), [moment](moment.md) and [pseudo-expectation](pseudo-expectation.md), with $V(T)$ the set of vertices touched by $T$. Let $n > 0$ and $0 \le \omega \le n$.

**Theorem (Barak, Hopkins, Kelner, Kothari, Moitra and Potechin).**

1. For every $S$ with $|S| \le d$ and every set $T$ of edges, the Fourier coefficient of $G \mapsto \tilde{\mathbb{E}}_G[x_S]$ at $T$ is $\mathbb{E}_{(G,x) \sim G(n,1/2,\omega)} [\chi_T(G) \, x_S]$ if $|V(T) \cup S| \le \tau$, and $0$ otherwise; the planted expectation $\mathbb{E}_{(G,x) \sim G(n,1/2,\omega)} [\chi_T(G) \, x_S]$ equals $(\omega/n)^{|V(T) \cup S|}$; and the average over $G \sim G(n, 1/2)$ of $\tilde{\mathbb{E}}_G[x_S] \, \chi_T(G)$ equals the truncated coefficient of $(S, T)$.

2. **Exact fooling.** Write a test as $f_G(x) = \sum_S c_S(G) \, x_S$ with $c_S(G) = \sum_T \widehat{c_S}(T) \, \chi_T(G)$, so that $f$ is a combination of test terms $x_S \chi_T$. If every test term with $\widehat{c_S}(T) \ne 0$ satisfies $|S| \le d$ and the vertex cutoff $|V(T) \cup S| \le \tau$, then

$$
\mathbb{E}_{G \sim G(n,1/2)} \, \tilde{\mathbb{E}}_G\, f_G = \mathbb{E}_{(G,x) \sim G(n,1/2,\omega)} \, f_G(x) .
$$

The cutoff counts vertices, not edges: for $S = \emptyset$ and $T$ a matching of $\lfloor \tau/2 \rfloor + 1$ edges, the test $\chi_T$ has edge degree at most $\tau$ but touches more than $\tau$ vertices; its pseudo-calibrated average is $0$, while its planted expectation $(\omega/n)^{|V(T)|}$ is positive when $\omega > 0$.

## Remarks

The source plants a clique of exactly $\omega$ vertices in §2.1; its Lemma 5.2 uses the independent-inclusion law, which gives the moments in item 1. About the pseudo-calibration condition (2.2) of §2.1, the authors write that "(2.2) implies that for every simple strong constraint of the clique problem— a function f such that f (G, x) = 0 for every x that is a characteristic vector of an ω-clique in G— it must hold that ẼG fG = 0. But even beyond these “strong constraints”, (2.2) implies that the pseudo-expectation satisfies many weak constraints as well, such as the fact that a vertex of high degree is more likely to be in the clique" (§2.1, numbering of arXiv:1604.03084v2). In the parameter regime of §5, their Lemma 5.4 reads "With high probability, Ẽ[1] = 1 ± n^{−Ω(ε)} and Ẽ[∑_{i∈[n]} x_i] = ω · (1 ± n^{−Ω(ε)})", and their Lemma 5.5 reads "With probability 1, if S ⊆ [n] of size at most d is not a clique in G, then Ẽ[x_S] = 0."

## Sources

- Boaz Barak, Samuel B. Hopkins, Jonathan A. Kelner, Pravesh K. Kothari, Ankur Moitra, Aaron Potechin, "A nearly tight sum-of-squares lower bound for the planted clique problem", *SIAM Journal on Computing* 48(2), 2019, https://doi.org/10.1137/17M1138236; numbering of arXiv:1604.03084v2 (Section 2.1, the pseudo-calibration equation; Section 5 with its parameter box; Definition 5.1, the vertex cutoff; Lemma 5.2, the moments $(\omega/n)^{|V(T) \cup S|}$ of the independent-inclusion planted law; Lemma 5.3, whose printed edge-degree hypothesis is narrowed here to the vertex cutoff that its proof in Appendix A.1 uses; Lemmas 5.4 and 5.5; Sections 6 and 7).
