# An order-2 recursion scheme fails to terminate almost surely exactly when one polynomial falls below another

For any positive integer $k$ and any polynomials $P, Q$ in $x_1, \ldots, x_k$ with non-negative integer coefficients, there is an order-$2$ [probabilistic higher-order recursion scheme](phors-scheme.md) $\mathcal{G}^2_{P,Q}$, computable from $P$ and $Q$, whose termination probability $\mathcal{P}(\mathcal{G}^2_{P,Q})$ is strictly less than $1$ if and only if $P(n_1, \ldots, n_k) < Q(n_1, \ldots, n_k)$ for some $n_1, \ldots, n_k \in \mathbb{N}$.

## Depends on

- [Probabilistic higher-order recursion schemes](phors-scheme.md)
- [Order of a probabilistic higher-order recursion scheme](phors-order.md)
- [Termination probability of a probabilistic higher-order recursion scheme](phors-termination-probability.md)
- [Almost-sure termination of a probabilistic higher-order recursion scheme](phors-almost-sure-termination.md)

## Proof depends on

None.

## Expansion

- Prove that for the order-$1$ scheme $\mathcal{G}_1$ with rules $S = F\,\mathtt{e} \oplus_1 \Omega$ and $F\,x = x \oplus_p F(F\,x)$ ($p \in [0, 1]$), the termination probability $\mathcal{P}(\mathcal{G}_1)$ is the least solution in $[0, 1]$ of $r = p + (1 - p)r^2$, equal to $p/(1 - p)$ when $0 \le p < \frac{1}{2}$ and $1$ when $\frac{1}{2} \le p \le 1$ (stated without proof in Kobayashi, Dal Lago and Grellois, 2020, LMCS 16(4:2), Example 2.3, p. 2:6, and Example 4.5, p. 2:20).
- Prove that for Church numerals $m_1, m_2$, the function $\mathtt{CheckLt}\,m_1\,m_2 = \lambda x\,y.\,(\mathtt{NatToPr}\,m_1\,x\,y) \oplus_{1/2} (\mathtt{NatToPr}\,m_2\,y\,x)$ picks $x$ with probability $\tfrac12 + \tfrac12\bigl(2^{-[m_2]} - 2^{-[m_1]}\bigr)$, which is below $\tfrac12$ exactly when $[m_1] < [m_2]$ (Kobayashi, Dal Lago and Grellois, 2020, LMCS 16(4:2), Section 3.1, p. 2:12).
- Prove that if $g_1$ and $g_2$ pick their second argument with probabilities $2^{-m_1}$ and $2^{-m_2}$, then $\mathtt{AddPr}\,g_1\,g_2$ picks its second argument with probability $2^{-(m_1+m_2)}$ (Kobayashi, Dal Lago and Grellois, 2020, LMCS 16(4:2), Section 3.2, pp. 2:13–2:14).

## Sources

- Naoki Kobayashi, Ugo Dal Lago and Charles Grellois, "On the Termination Problem for Probabilistic Higher-Order Recursive Programs", [*Logical Methods in Computer Science* 16(4), Article 2, 2020, pp. 2:1–2:57](https://lmcs.episciences.org/6817/pdf) (doi:10.23638/LMCS-16(4:2)2020; published LMCS PDF SHA-256 `c676398dfb3602bdf37055c85123038508f320370d890c70226b6bb78c5920a1`): Example 2.3 (p. 2:6), Section 3.1 (p. 2:12), Section 3.2 and Figure 3 (pp. 2:13–2:15), Theorem 3.2 (p. 2:14), Example 4.5 (p. 2:20).
