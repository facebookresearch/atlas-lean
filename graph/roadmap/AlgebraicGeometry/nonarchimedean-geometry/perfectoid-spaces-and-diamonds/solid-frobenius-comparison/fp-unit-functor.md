# Action of continuous $\mathbb F_p$-valued functions on the unit $\varphi$-module

Let $p$ be a prime, let $X=\operatorname{Spa}(A,A^+)$ be an affinoid perfectoid space over $\mathbb Z_p$ that is strictly totally disconnected, meaning that every étale cover of $X$ splits, and let $\pi\in A^+$ be a pseudouniformizer, that is, a topologically nilpotent unit of $A$, that divides $p$ in $A^+$. Let $\mathbb F_p(X)$ be the ring of continuous maps from the underlying topological space $|X|$ of $X$ to the discrete space $\mathbb F_p$, and let $c:\mathbb F_p(X)\to A^+/\pi$ be the [ring homomorphism](local-fp-scalars.md) that sends $h$ to $\sum_{i\in\mathbb F_p}i\,e_i$, where $e_i$ is the image of the idempotent of $A^+$ that is $1$ on the open and closed subset $\{h=i\}$ of $|X|$ and $0$ on its complement.

Every $h\in\mathbb F_p(X)$ satisfies $h^p=h$, so $c(h)$ is fixed by the Frobenius endomorphism $\varphi(a)=a^p$ of $A^+/\pi$. It follows that multiplication by $c(h)$ on the [solid almost module](torsion-coefficients.md) $A^{+a}/\pi$ underlying the [unit $\varphi$-module](almost-frobenius-unit.md) commutes with the structure map of that $\varphi$-module. In this way the ring $\mathbb F_p(X)$ acts on the unit $\varphi$-module: multiplication defines a homomorphism

$$
\mathbb F_p(X)\longrightarrow\operatorname{End}_\varphi(A^{+a}/\pi),\qquad h\longmapsto c(h),
$$

of associative algebras in the derived $\infty$-category of $\mathbb F_p$-modules. Here $\operatorname{End}_\varphi(A^{+a}/\pi)$ is the complex of maps from the unit $\varphi$-module to itself in the $\infty$-category of [$\varphi$-modules](phi-enhancement.md). In the description of such complexes as fibres, $h$ goes to the endomorphism $c(h)$ of $A^{+a}/\pi$ with the zero homotopy.

## Depends on

- [Solid almost modules over the plus ring modulo a pseudouniformizer](torsion-coefficients.md)
- [Categories of $\varphi$-modules over the plus ring modulo a pseudouniformizer](phi-enhancement.md)
- [The unit $\varphi$-module over the plus ring modulo a pseudouniformizer](almost-frobenius-unit.md)
- [Local Fp Scalars](local-fp-scalars.md)
- [Is Etale](../perfectoid-untilting-sites/is-etale.md)

## Sources

- L. Mann, *A p-adic 6-functor formalism in rigid-analytic geometry*, Ph.D. thesis, 2022, arXiv:2206.02022v1, <https://arxiv.org/abs/2206.02022v1>: Definition 3.9.1(a), p. 244 (functoriality of the Frobenius); Definition 2.12.23(c), pp. 159–160, and Proposition 3.9.8, p. 249 (the $\mathbb F_p(X)$-linear structure of the unit $\varphi$-module, in characteristic $p$); Definition 3.9.21(a), pp. 255–256 (untilts over $\mathbb Z_p$). L. Mann's publication list names this version as the Ph.D. thesis (<https://mannluca.github.io>, read 28 December 2026).
- P. Scholze, "Étale cohomology of diamonds", arXiv:1709.07343v4, 2026, <https://arxiv.org/abs/1709.07343v4>: Definition 7.15, p. 36 (strictly totally disconnected spaces). The arXiv listing states that the final version is to appear in *Astérisque* (arXiv:1709.07343v4, listing read 28 December 2026).
