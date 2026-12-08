# Kesten's spectral radius criterion for amenability

A finitely generated group $G$ with finite symmetric generating set $S$ is amenable if and only if the Markov operator $M_S$ of the simple random walk on $\ell^2(G)$ has operator norm (spectral radius) equal to $1$.

**Theorem (Kesten, 1959).** Let $G$ be a finitely generated group with a finite symmetric generating set $S = S^{-1}$ ($|S| \ge 1$), and let $M_S \colon \ell^2(G) \to \ell^2(G)$ be the self-adjoint Markov averaging operator

$$
(M_S f)(x) = \frac{1}{|S|} \sum_{s \in S} f(s^{-1} x) \qquad (f \in \ell^2(G),\; x \in G).
$$

Then $G$ is amenable (admits a left-invariant mean) if and only if the operator norm (equivalently, the spectral radius) of $M_S$ satisfies

$$
\|M_S\|_{\ell^2(G) \to \ell^2(G)} = 1.
$$

Equivalently, $G$ is amenable if and only if the $2n$-step return probability $p^{(2n)}(1, 1) = \langle M_S^{2n} \delta_1, \delta_1 \rangle$ satisfies $\limsup_{n \to \infty} p^{(2n)}(1, 1)^{1/(2n)} = 1$.

## Depends on

- [Left-invariant mean on a group](../left-invariant-mean.md)
- [Amenable group (Følner condition)](../is-amenable.md)
- [Finitely generated group](../../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

- [Reiter's condition P_p characterizing amenability](reiter-condition-for-amenability.md)
- [A finitely generated group admits a left-invariant mean if and only if it satisfies the Følner condition](../invariant-means-and-the-folner-condition.md)

## Expansion

Split out: (1) self-adjointness and contraction bound $\|M_S\| \le 1$ on $\ell^2(G)$; (2) forward direction from Reiter's condition $(P_2)$: almost-invariant unit vectors $f \in \ell^2(G)$ satisfy $\|M_S f - f\|_2 \le \max_{s \in S} \|s \cdot f - f\|_2 < \varepsilon$, hence $\|M_S\| = 1$; (3) converse direction: from $\|M_S\| = 1$, choose unit vectors $f_n \in \ell^2(G)$ with $|\langle M_S f_n, f_n \rangle| \to 1$; replacing $f_n$ by $|f_n|$ (which has $\||f_n|\|_2 = 1$ and satisfies $\langle M_S |f_n|, |f_n| \rangle \ge |\langle M_S f_n, f_n \rangle|$, handling $-1$ in the spectrum for bipartite Cayley graphs), so $\sum_{s \in S} \|s \cdot |f_n| - |f_n|\|_2^2 \to 0$ via $2|S|(1 - \langle M_S u, u \rangle)$, establishing Reiter's condition $(P_2)$ and hence a left-invariant mean; and (4) identification of $\|M_S\|$ with $\limsup_{n \to \infty} p^{(2n)}(1,1)^{1/(2n)}$ via the spectral theorem (Kesten 1959 Theorem 1).

## Sources

- Harry Kesten, *Full Banach mean values on countable groups*, Math. Scand. 7 (1959), 146–156, [DOI 10.7146/math.scand.a-10568](https://doi.org/10.7146/math.scand.a-10568), Theorem 1.
- Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, New Mathematical Monographs, vol. 11, Cambridge University Press (2008), Appendix G, Theorem G.4.4, [DOI 10.1017/CBO9780511542749](https://doi.org/10.1017/CBO9780511542749).
