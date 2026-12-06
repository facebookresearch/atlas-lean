# Kim–Shahidi symmetric-cube and Kim symmetric-fourth functorial lifts

Every cuspidal automorphic representation $\pi$ of $\mathrm{GL}_2(\mathbb{A}_K)$ admits functorial transfers $\mathrm{Sym}^3(\pi)$ to $\mathrm{GL}_4(\mathbb{A}_K)$ (Kim–Shahidi) and $\mathrm{Sym}^4(\pi)$ to $\mathrm{GL}_5(\mathbb{A}_K)$ (Kim), yielding the Kim–Sarnak bound $7/64$ toward the Ramanujan–Petersson conjecture.

Let $K$ be a number field and let $\pi = \bigotimes'_v \pi_v$ be a cuspidal automorphic representation of $\mathrm{GL}_2(\mathbb{A}_K)$. For $m \in \{3, 4\}$, let $\mathrm{Sym}^m$ from $\mathrm{GL}_2(\mathbb{C})$ to $\mathrm{GL}_{m+1}(\mathbb{C})$ be the $(m+1)$-dimensional irreducible symmetric-power representation, sending $\mathrm{diag}(\alpha, \beta)$ to $\mathrm{diag}(\alpha^m, \alpha^{m-1}\beta, \dots, \beta^m)$.

**Theorem (Kim–Shahidi symmetric-cube lift, Kim symmetric-fourth lift, and Kim–Sarnak bound).**

1. **Symmetric-cube transfer (Kim–Shahidi, 2002).** There exists an automorphic representation $\mathrm{Sym}^3(\pi)$ of $\mathrm{GL}_4(\mathbb{A}_K)$ that is a functorial transfer of $\pi$ along $\mathrm{Sym}^3 \colon {}^L\mathrm{GL}_2 \to {}^L\mathrm{GL}_4$ (matching unramified Satake parameters at every unramified finite place $v$ and matching local Langlands parameters at all archimedean places). It is cuspidal unless $\pi$ is dihedral or tetrahedral (of $A_4$-type).
2. **Symmetric-fourth transfer (Kim, 2003).** There exists an automorphic representation $\mathrm{Sym}^4(\pi)$ of $\mathrm{GL}_5(\mathbb{A}_K)$ that is a functorial transfer of $\pi$ along $\mathrm{Sym}^4 \colon {}^L\mathrm{GL}_2 \to {}^L\mathrm{GL}_5$. It is cuspidal unless $\pi$ is dihedral, tetrahedral, or octahedral (of $S_4$-type).
3. **Kim–Sarnak (over $\mathbb{Q}$) and Blomer–Brumley (general $K$) bounds toward Ramanujan–Petersson.** For every unitary cuspidal automorphic representation $\pi$ of $\mathrm{GL}_2(\mathbb{A}_K)$ (established by Kim–Sarnak for $K = \mathbb{Q}$ and extended to arbitrary number fields $K$ by Blomer–Brumley) and every unramified finite place $v$ with Satake parameter $\mathrm{diag}(\alpha_v, \beta_v)$ ($\lvert \alpha_v \beta_v \rvert = 1$),

    $$q_v^{-7/64} \le \lvert \alpha_v \rvert \le q_v^{7/64}, \qquad q_v^{-7/64} \le \lvert \beta_v \rvert \le q_v^{7/64},$$

    and at every real archimedean place the Laplace eigenvalue $\lambda$ of a Maass cusp form satisfies $\lambda \ge 1/4 - (7/64)^2 = 975/4096$.

## Expansion

Break into: (1) Kim–Shahidi functoriality of the Rankin–Selberg product $\mathrm{GL}_2 \times \mathrm{GL}_3 \to \mathrm{GL}_6$ using the exceptional group $E_6$ in the Langlands–Shahidi method and the $\mathrm{GL}_6$ converse theorem; (2) extraction of $\mathrm{Sym}^3(\pi)$ on $\mathrm{GL}_4$ from decomposing $\pi \boxtimes \mathrm{Sym}^2(\pi)$ as $\mathrm{Sym}^3(\pi) \boxplus (\pi \otimes \omega_\pi)$; (3) Kim's exterior-square transfer $\bigwedge^2 \colon \mathrm{GL}_4 \to \mathrm{GL}_6$ via $E_7$ and extraction of $\mathrm{Sym}^4(\pi)$ on $\mathrm{GL}_5$; (4) cuspidality criteria for $\mathrm{Sym}^3$ and $\mathrm{Sym}^4$ via Kim–Shahidi (Duke Math. J. 2002); and (5) applying Luo–Rudnick–Sarnak for $\mathrm{GL}_5$ to $\mathrm{Sym}^4(\pi)$ to obtain $3/26$, refined to $7/64$ by Kim–Sarnak (over $\mathbb{Q}$) and Blomer–Brumley (over general $K$).

## Depends on

- [Gelbart–Jacquet symmetric-square functorial lift from GL₂ to GL₃](gelbart-jacquet-symmetric-square-lift.md), for the $\mathrm{Sym}^2(\pi)$ lift to $\mathrm{GL}_3$
- [Langlands–Shahidi method for meromorphic continuation of automorphic L-functions](langlands-shahidi-meromorphic-continuation.md), for Langlands–Shahidi analytic properties of exterior-square and twisted symmetric-power $L$-functions
- [Cogdell–Piatetski-Shapiro converse theorem for GLₙ](cogdell-piatetski-shapiro-converse-theorem-gln.md), for the $(n - 2)$-twist converse theorem on $\mathrm{GL}_4$ and $\mathrm{GL}_6$
- [Jacquet–Shalika bounds on Satake parameters](../automorphic-representations-of-gl-n/jacquet-shalika-bounds.md), for Jacquet–Shalika bounds on Satake parameters

## Proof depends on

- [Gelbart–Jacquet symmetric-square functorial lift from GL₂ to GL₃](gelbart-jacquet-symmetric-square-lift.md), for feeding $\mathrm{Sym}^2(\pi)$ into the $\mathrm{GL}_2 \times \mathrm{GL}_3$ lift
- [Langlands–Shahidi method for meromorphic continuation of automorphic L-functions](langlands-shahidi-meromorphic-continuation.md), for proving niceness of twisted $L$-functions via $E_6$, $E_7$, and $E_8$
- [Cogdell–Piatetski-Shapiro converse theorem for GLₙ](cogdell-piatetski-shapiro-converse-theorem-gln.md), for deducing automorphy of $\mathrm{Sym}^3(\pi)$ and $\mathrm{Sym}^4(\pi)$
- [Jacquet–Shalika bounds on Satake parameters](../automorphic-representations-of-gl-n/jacquet-shalika-bounds.md), for converting automorphy of $\mathrm{Sym}^4(\pi)$ into the exponent $7/64$

## Sources

- H. H. Kim and F. Shahidi, "Functorial products for GL₂ × GL₃ and the symmetric cube for GL₂" (with an appendix by C. J. Bushnell and G. Henniart), Ann. of Math. (2) 155 (2002), 837–893, Theorem A and Theorem B ([DOI](https://doi.org/10.2307/3062134)).
- H. H. Kim and F. Shahidi, "Cuspidality of symmetric powers with applications", Duke Math. J. 112 (2002), 177–197, §2–§3 ([DOI](https://doi.org/10.1215/S0012-7094-02-11215-0)).
- H. H. Kim, "Functoriality for the exterior square of GL₄ and the symmetric fourth of GL₂" (with Appendix 1 by D. Ramakrishnan and Appendix 2 by H. H. Kim and P. Sarnak), J. Amer. Math. Soc. 16 (2003), 139–183, Theorem B and Appendix 2 Proposition 2 ([DOI](https://doi.org/10.1090/S0894-0347-02-00410-1)).
- V. Blomer and F. Brumley, "On the Ramanujan conjecture over number fields", Ann. of Math. (2) 174 (2011), 581–605, Theorem 1 ([DOI](https://doi.org/10.4007/annals.2011.174.1.18)).
