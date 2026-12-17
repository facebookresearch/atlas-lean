# The essential skeleton equals the skeleton of a good minimal dlt-model

In the setting of [dlt-models of a degeneration](dlt-model-of-a-degeneration-and-its-skeleton.md), let $k$ be a field of characteristic $0$, $C$ a connected smooth curve over $k$ with a $k$-point $s$ and $C^\circ=C\setminus\{s\}$, and $X$ a smooth proper $C^\circ$-scheme with geometrically connected fibers whose relative canonical divisor $K_X$ is semi-ample over $C^\circ$. Let $\operatorname{Sk}(X_K)$ be the union, over all nonzero regular pluricanonical forms $\omega$ on $X_K$, of the sets where the [weight function](weight-function-of-a-pluricanonical-form.md) $\operatorname{wt}_\omega$ takes its minimum. If $\mathcal X$ is a good minimal dlt-model of $X$ over $C$, then

$$\operatorname{Sk}(X_K)=\operatorname{Sk}(\mathcal X).$$

## Depends on

- [Dlt-model of a degeneration and its skeleton](dlt-model-of-a-degeneration-and-its-skeleton.md)
- [Weight function of a pluricanonical form on the Berkovich analytification](weight-function-of-a-pluricanonical-form.md)

## Proof depends on

- [The weight function increases under retraction to an sncd skeleton](weight-function-increases-under-retraction-to-an-sncd-skeleton.md)

## Expansion

- Prove that if $K_X$ is semi-ample over $C^\circ$ and $\mathcal X$ is a dlt-model of $X$, then for every $m\ge1$ and every nonzero $m$-pluricanonical form $\omega$ on $X_K$, the set where $\operatorname{wt}_\omega$ takes its minimum lies in $\operatorname{Sk}(\mathcal X)$ (Nicaise and Xu, 2016, arXiv:1307.4041v2, Proposition 3.3.2 and its proof, pp. 10–11).
- Prove that for every affine open subscheme $\mathcal U$ of $\mathcal X$, the $R$-algebra of regular functions on the $t$-adic completion of $\mathcal U_R$ is the algebra of analytic functions on $\operatorname{red}_{\mathcal X}^{-1}(\mathcal U_s)$ of absolute value at most $1$ (used without proof in Nicaise and Xu, 2016, arXiv:1307.4041v2, proof of Proposition 3.3.2, p. 11, citing de Jong, 1995, *Crystalline Dieudonné module theory via formal and rigid geometry*, 7.4.1).
- Prove that for such a function $g$ and $x\in\operatorname{red}_{\mathcal X}^{-1}(\mathcal U_s)$ there is an irreducible component $E$ of $\mathcal X_s$ whose closure contains $\operatorname{red}_{\mathcal X}(x)$ with $|g(x')|\ge|g(x)|$ for the point $x'$ of $\operatorname{red}_{\mathcal X}^{-1}$ of the generic point of $E$ (used without proof in Nicaise and Xu, 2016, arXiv:1307.4041v2, proof of Proposition 3.3.2, p. 11, citing Berkovich, 1990, *Spectral theory and analytic geometry over non-archimedean fields*, 2.4.4).
- Prove that if $m(K_{\mathcal X}+(\mathcal X_s)_{\mathrm{red}})$ is Cartier and $\omega$ is a section of $\mathcal O_{\mathcal X}(m(K_{\mathcal X}+(\mathcal X_s)_{\mathrm{red}}))$ over a neighborhood of $\mathcal X_s$ with $\operatorname{div}_{\mathcal X^{\mathrm{snc}}}(\omega)+m(\mathcal X_s)_{\mathrm{red}}$ effective and not containing $y\in\mathcal X^{\mathrm{snc}}_s$, then $\operatorname{wt}_\omega$ vanishes on $\operatorname{Sk}(\mathcal X)\cap\operatorname{red}_{\mathcal X}^{-1}(y)$ and is nonnegative on $X_K^{\mathrm{an}}$ (stated without proof in Nicaise and Xu, 2016, arXiv:1307.4041v2, proof of Theorem 3.3.3, p. 11).

## Sources

- Johannes Nicaise and Chenyang Xu, *The essential skeleton of a degeneration of algebraic varieties*, [arXiv:1307.4041v2](https://arxiv.org/abs/1307.4041v2) (2016), read; published as American Journal of Mathematics 138 (2016), no. 6, 1645–1667, Theorem 3.3.3 and its proof, p. 11.
