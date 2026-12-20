# Stable projection formula for toral homoclinic points

**Lemma (Manning and Schmidt, §1).** Let $n\ge 2$ and let $A\in\mathrm{GL}(n,\mathbb Z)$ be hyperbolic, meaning that no eigenvalue of $A$ has modulus one. Write $\pi:\mathbb R^n\to\mathbb T^n=\mathbb R^n/\mathbb Z^n$ for the quotient map and $T_A$ for the torus automorphism defined by $T_A(\pi(v))=\pi(Av)$. Let $S_A=\{v:A^jv\to0\text{ as }j\to+\infty\}$ and $U_A=\{v:A^{-j}v\to0\text{ as }j\to+\infty\}$ be the stable and unstable subspaces of $\mathbb R^n$, respectively, and let $P_s$ be the projection onto $S_A$ along $U_A$ in the splitting $\mathbb R^n=S_A\oplus U_A$. A point $x\in\mathbb T^n$ satisfies $T_A^j x\to0$ as $|j|\to\infty$ if and only if $x=\pi(P_s m)$ for some $m\in\mathbb Z^n$.

Manning and Schmidt describe these points as the images under $\pi$ of the intersections $S_A\cap(U_A+m)$ for integer vectors $m$. If $w$ belongs to this intersection, then $w\in S_A$ and $m-w\in U_A$. The unique decomposition of $m$ into its stable and unstable components therefore gives $w=P_s m$. Conversely, $m-P_s m\in U_A$, so $P_s m$ belongs to both $S_A$ and $U_A+m$.

## Depends on

- [Hyperbolicity of a linear map](is-hyperbolic-linear.md)

## Sources

- A. Manning and K. Schmidt, [*Common Homoclinic Points of Commuting Toral Automorphisms*](https://doi.org/10.1007/bf02785584), *Israel Journal of Mathematics* **114** (1999), 289–299. [ESI Preprint 503 (1997)](https://www.esi.ac.at/preprints/esi503.pdf), §1, printed p. 1 (PDF p. 2), display immediately before (1.1).
