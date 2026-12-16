# Coefficient expansions of algebraic branches

Let $f$ be holomorphic near $0$ and satisfy $P(z,f(z))=0$ there for a nonzero polynomial $P\in\mathbb C[z,y]$. Write $f_n=[z^n]f(z)$ and suppose the Taylor series has radius $0<\rho<\infty$. Let $\xi_1,\ldots,\xi_r$ be the distinct singular points of this branch on $|z|=\rho$. At each point let $m_j$ be the local branching type, the denominator for the powers in the convergent Puiseux series of the branch. Take $m_j=1$ at a pole; at a nonpolar singularity $m_j\ge2$.

If $r=1$ and the singularity is not a pole, there are an integer $k_1$ and complex constants $d_{1,k}$ such that the rescaled coefficients have the complete asymptotic expansion

$$
\xi_1^n f_n\sim\sum_{k\ge k_1}d_{1,k}\,n^{-1-k/m_1}\qquad(n\longrightarrow\infty).
$$

Here a complete expansion means that, for each integer $K\ge k_1$, the error after the term indexed by $K$ is $o(n^{-1-K/m_1})$. At a pole the expansion for $\xi_1^n f_n$ terminates in a polynomial in $n$; this describes its asymptotics, not eventual equality with the polynomial.

If $r\ge2$, there are $\varepsilon>0$ and sequences $u_j(n)$, one local contribution per singularity, such that

$$
f_n=\sum_{j=1}^r\xi_j^{-n}u_j(n)+O\bigl((\rho+\varepsilon)^{-n}\bigr).
$$

For each $j$, $u_j(n)$ has a complete expansion on the scale $n^{-1-k/m_j}$, indexed by integers $k\ge k_j$ for some $k_j\in\mathbb Z$, with complex coefficients $d_{j,k}$. At a pole the expansion is a polynomial. These expansions have no logarithmic terms. Contributions from distinct points retain their separate phases and may partially cancel.

## Expansion

A prerequisite in Analysis is the exact Taylor coefficient at zero of the principal power $(1-w)^s$ for real $s$ (Flajolet–Sedgewick, §VI.2, p. 380, display before (11)). Distinguish transfer at a single boundary point from transfer at several points in the expansion of this node.

## Depends on

- [Algebraic holomorphic germs](algebraic-holomorphic-germ.md)
- [Convergent Puiseux expansion of an algebraic branch](convergent-local-puiseux-expansion.md)
- [Wiman Taylor coefficient](../../../../../Analysis/complex-analysis/entire-functions/growth-of-entire-functions/wiman-valiron-theory/wiman-taylor-coefficient.md)

## Proof depends on

- [Continuation away from exceptional values](continuation-off-exceptional-values.md)
- [Transfer of an expansion at one singularity](../transfer-theorems/single-singularity-transfer.md)
- [Transfer of expansions at several dominant singularities](../transfer-theorems/multiple-singularity-transfer.md)
- [Coefficient expansion of an algebraic power](../transfer-theorems/algebraic-power-coefficients.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), first edition, Cambridge University Press, 2009: §VII.7, Definition VII.6, (76), p. 494; §VII.7.1, (78) and Lemma VII.4, pp. 495–496, Theorem VII.7 and footnote 13, p. 498; §VII.7.2, opening paragraph, p. 500, Theorem VII.8, (82)–(83), its proof and the cancellation example, p. 501. The proof identifies the local contributions by transfer; (82)–(83) specify their asymptotic form, not a formula with a prescribed finite binomial cutoff.
- For the transfer results invoked there: same edition, Theorems VI.1, VI.4 and VI.5, pp. 381, 393 and 398–399, respectively; [authors’ errata](https://ac.cs.princeton.edu/errata/), p. 393, for the normalising substitution in the proof of VI.4.
