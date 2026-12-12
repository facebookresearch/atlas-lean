# Simulating the path and cycle tests by one finite-language query

Let $Q_1$ be the [left query constructed from a Post correspondence instance](left-query-of-the-post-correspondence-encoding.md), and let $C,P$ be its [particular cycle and path tests](post-correspondence-by-path-and-cycle-tests.md), with languages $K_\circ,M_\to$. The construction gives a single Boolean query $Q_2$ with three atoms:

$$
Q_2=\bigl(x\xrightarrow{K}x\bigr)\land\bigl(y\xrightarrow{L}x\bigr)\land\bigl(y\xrightarrow{M}z\bigr).
$$

Use the marker notation of the left query. Write $+$ for language union, read letters as singleton languages, and let $T$ consist of the words $V_i$ with their initial $\widehat{b'}$ removed. The cycle and path languages are

$$
K=K_\circ+(c+\widehat b+\widehat{b'})(\widehat c+b+b'),\qquad M=M_\to+\widehat h+s+s'.
$$

The connecting language is

$$
\begin{aligned}
L={}&\varepsilon+ I+hI+\widehat h I+c h I+h_\infty+(\Sigma+s+s'+b)I\\
 &+\widehat\Sigma+\widehat h\widehat\Sigma+T+\widehat{b'}T+\widehat{s_\infty}\\
 &+(s+s')\widehat\Sigma+(\widehat s+\widehat{s'})\widehat\Sigma
 +(\widehat b+\widehat{b'})(\widehat s+\widehat{s'})\widehat\Sigma.
\end{aligned}
$$

For every [atom-injective expansion](atom-injective-quotients-of-expansions.md) $F$ of $Q_1$, $Q_2$ accepts $F$ under atom-injective semantics if and only if $C$ or $P$ accepts $F$ under those semantics. This equivalence concerns expansions of this $Q_1$, not all graph databases.

## Depends on

- [The left query of the Post correspondence encoding](left-query-of-the-post-correspondence-encoding.md)
- [The two path and cycle tests](post-correspondence-by-path-and-cycle-tests.md)
- [Atom-injective expansions](atom-injective-quotients-of-expansions.md)
- [Conjunctive regular path queries under injective semantics](crpqs-under-injective-semantics.md)

## Proof depends on

None beyond the construction and the indicated semantics.

## Expansion

The remaining case analysis is the proof of Claim D.3: exhibit the appropriate connector and dummy word when either test succeeds, and exclude a match using both dummy languages at once. No general closure of these queries under union is assumed.

## Sources

- Diego Figueira and Miguel Romero, [“Conjunctive Regular Path Queries under Injective Semantics”](https://doi.org/10.1145/3584372.3588664), PODS 2023, pp. 231–240. [arXiv:2304.06232v1](https://arxiv.org/abs/2304.06232v1), Appendix D, Figure 11, the definitions of the dummy and connecting languages after Claim D.2, and Claim D.3.
