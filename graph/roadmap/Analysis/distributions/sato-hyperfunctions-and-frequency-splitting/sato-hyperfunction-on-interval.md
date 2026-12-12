# Sato hyperfunctions on an open subset of the real line

Let $I\subseteq\mathbb{R}$ be open. A complex neighborhood of $I$ is an open set $U\subseteq\mathbb{C}$ with $U\cap\mathbb{R}=I$, so that $I$ is a closed subset of $U$. For an open set $W\subseteq\mathbb{C}$, write $\mathcal{O}(W)$ for the complex vector space of holomorphic functions on $W$.

Fix a complex neighborhood $U$ of $I$ and put $U_\pm=\{z\in U:\pm\operatorname{Im}z>0\}$, so that $U\setminus I$ is the disjoint union of $U_+$ and $U_-$. Since $I$ has empty interior in $\mathbb{C}$, the set $U\setminus I$ is dense in $U$, so restriction $\mathcal{O}(U)\to\mathcal{O}(U\setminus I)$ is injective; identify $\mathcal{O}(U)$ with its image. The space of hyperfunctions on $I$ is the quotient complex vector space

$$
\mathcal{B}(I)=\mathcal{O}(U\setminus I)/\mathcal{O}(U).
$$

The class of $F\in\mathcal{O}(U\setminus I)$ is written $[F]$. It is zero exactly when $F$ is the restriction of a function holomorphic on all of $U$. With $F_\pm$ the restriction of $F$ to $U_\pm$, the class is also written as a formal difference of boundary values from above and below,

$$
[F]=F_+(x+i0)-F_-(x-i0)\qquad(x\in I).
$$

Since $F\in\mathcal{O}(U)$ implies $F'\in\mathcal{O}(U)$, the complex derivative induces a well-defined $\mathbb{C}$-linear map $D:\mathcal{B}(I)\to\mathcal{B}(I)$, the derivative of hyperfunctions:

$$
D[F]=[F'].
$$

The degenerate case $I=\varnothing$ is included: then $U\subseteq\mathbb{C}\setminus\mathbb{R}$, $U\setminus I=U$ and $\mathcal{B}(\varnothing)=0$.

## Depends on

- [Holomorphic function](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Complex derivative at a point](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/complex-derivative.md)
- [Quotient module](../../../Algebra/modules/quotient-module.md)

## Proof depends on

None.

## Related topics

- [Neighborhood independence of hyperfunctions](hyperfunction-neighborhood-independence.md) — up to canonical isomorphism, $\mathcal{B}(I)$ does not depend on the choice of $U$.
- [The tempered distributions $(x \pm i\varepsilon)^{-1}$ converge as $\varepsilon \to 0^+$](../sokhotski-plemelj-formula/exists-tempered-distribution-tendsto-inv.md) — boundary values of $1/z$ from above and below.

## Sources

- Mikio Sato, "Theory of hyperfunctions I", *Journal of the Faculty of Science, University of Tokyo, Section I* 8 (1959), 139–193.
- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, §9.1 (hyperfunctions in one variable).
- Akira Kaneko, *Introduction to Hyperfunctions*, Mathematics and Its Applications (Japanese Series), Kluwer Academic Publishers, 1988.
- Roger Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §9.7.
