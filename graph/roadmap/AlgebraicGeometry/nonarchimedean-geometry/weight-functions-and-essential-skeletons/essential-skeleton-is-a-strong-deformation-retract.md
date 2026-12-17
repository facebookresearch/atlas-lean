# The essential skeleton is a strong deformation retract

In the setting of [dlt-models of a degeneration](dlt-model-of-a-degeneration-and-its-skeleton.md), let $k$ be a field of characteristic $0$, $C$ a connected smooth curve over $k$ with a $k$-point $s$ and $C^\circ=C\setminus\{s\}$, and $X$ a smooth projective $C^\circ$-scheme with geometrically connected fibers whose relative canonical divisor $K_X$ is semi-ample over $C^\circ$. Let $\operatorname{Sk}(X_K)$ be the union, over all nonzero regular pluricanonical forms $\omega$ on $X_K$, of the sets where the [weight function](weight-function-of-a-pluricanonical-form.md) $\operatorname{wt}_\omega$ takes its minimum. Then $\operatorname{Sk}(X_K)$ is a strong deformation retract of $X_K^{\mathrm{an}}$; in particular the inclusion $\operatorname{Sk}(X_K)\hookrightarrow X_K^{\mathrm{an}}$ is a homotopy equivalence.

## Depends on

- [Dlt-model of a degeneration and its skeleton](dlt-model-of-a-degeneration-and-its-skeleton.md)
- [Weight function of a pluricanonical form on the Berkovich analytification](weight-function-of-a-pluricanonical-form.md)

## Proof depends on

- [The essential skeleton equals the skeleton of a good minimal dlt-model](essential-skeleton-equals-the-skeleton-of-a-good-minimal-dlt-model.md)

## Expansion

- Prove that if $X$ is projective over $C^\circ$ and $K_X$ is semi-ample over $C^\circ$, then $X$ has a good minimal dlt-model over $C$ (stated without proof in Nicaise and Xu, 2016, arXiv:1307.4041v2, Theorem 2.3.6(1) and its proof, p. 6).
- Prove that if $\mathcal Y$ is a projective snc-model of $X$ over $C$, $K_X$ is semi-ample over $C^\circ$, and for some $m\ge1$ with $m(K_{\mathcal Y}+(\mathcal Y_s)_{\mathrm{red}})$ Cartier the $\mathcal O_C$-algebra $\bigoplus_{j\ge0}\pi_*\mathcal O_{\mathcal Y}(jm(K_{\mathcal Y}+(\mathcal Y_s)_{\mathrm{red}}))$, with $\pi\colon\mathcal Y\to C$ the structure morphism, is finitely generated over a neighborhood of $s$, then $X$ has a good minimal dlt-model over $C$ (used without proof in Nicaise and Xu, 2016, arXiv:1307.4041v2, proof of Theorem 2.3.6(1), p. 6, citing Hacon and Xu, 2013, *Existence of log canonical closures*, 2.12).
- Prove that if $\mathcal Y$ is a projective snc-model of $X$ over $C$ and $m$ is larger than the multiplicity of every component of $\mathcal Y_s$, with $m(K_{\mathcal Y}+(\mathcal Y_s)_{\mathrm{red}})$ Cartier, then the $\mathcal O_C$-algebra $\bigoplus_{j\ge0}\pi_*\mathcal O_{\mathcal Y}(j(m(K_{\mathcal Y}+(\mathcal Y_s)_{\mathrm{red}})-\mathcal Y_s))$ is finitely generated (used without proof in Nicaise and Xu, 2016, arXiv:1307.4041v2, proof of Theorem 2.3.6(1), p. 6, citing Birkar, Cascini, Hacon and McKernan, 2010, *Existence of minimal models for varieties of log general type*).
- Prove that for a projective dlt-model $\mathcal Y$ and a good minimal dlt-model $\mathcal X$ of $X$ ($X$ projective, $K_X$ semi-ample), $\operatorname{Sk}(\mathcal X)\subseteq\operatorname{Sk}(\mathcal Y)$ and $\operatorname{Sk}(\mathcal X)$ is obtained from $\operatorname{Sk}(\mathcal Y)$ by finitely many elementary collapses (used without proof in Nicaise and Xu, 2016, arXiv:1307.4041v2, Theorem 3.2.8 and its proof, pp. 9–10, citing de Fernex, Kollár and Xu, 2012, *The dual complex of singularities*, Corollary 22).
- Prove that for a proper snc-model $\mathcal Y$ over $C$, the skeleton of the toroidal embedding $\mathcal Y\setminus\mathcal Y_s\subseteq\mathcal Y$ is a strong deformation retract of the $k$-analytic space attached to the $t$-adic completion of $\mathcal Y$ (with $k$ trivially valued) (used without proof in Nicaise and Xu, 2016, arXiv:1307.4041v2, proof of Theorem 3.1.3, p. 7, citing Thuillier, 2007, *Géométrie toroïdale et géométrie analytique non archimédienne*, 3.26).
- Prove that $X_K^{\mathrm{an}}$ is canonically isomorphic to the fiber of that $k$-analytic space over the point $|t|=1/e$ of the open unit disc (used without proof in Nicaise and Xu, 2016, arXiv:1307.4041v2, proof of Theorem 3.1.3, p. 7, citing Nicaise, 2011, *Singular cohomology of the analytic Milnor fiber, and mixed Hodge structure on the nearby cohomology*, §4).
- Prove that this retraction and its strong deformation retraction commute with the map to the open unit disc, and that over $|t|=1/e$ the retraction restricts to $\rho_{\mathcal Y}\colon X_K^{\mathrm{an}}\to\operatorname{Sk}(\mathcal Y)$ (stated without proof in Nicaise and Xu, 2016, arXiv:1307.4041v2, proof of Theorem 3.1.3, p. 7).
- Prove that for a proper snc-model $\mathcal Y$ of $X$ over $C$, $\operatorname{Sk}(\mathcal Y)$ is a strong deformation retract of $X_K^{\mathrm{an}}$ (Nicaise and Xu, 2016, arXiv:1307.4041v2, Theorem 3.1.3 and its proof, p. 7).
- Prove that if $X$ is projective over $C^\circ$, $K_X$ is semi-ample and $\mathcal X$ is a good minimal dlt-model of $X$, then $\operatorname{Sk}(\mathcal X)$ is a strong deformation retract of $X_K^{\mathrm{an}}$ (Nicaise and Xu, 2016, arXiv:1307.4041v2, Corollary 3.2.9 and its proof, p. 10).

## Sources

- Johannes Nicaise and Chenyang Xu, *The essential skeleton of a degeneration of algebraic varieties*, [arXiv:1307.4041v2](https://arxiv.org/abs/1307.4041v2) (2016), read; published as American Journal of Mathematics 138 (2016), no. 6, 1645–1667, Corollary 3.3.5 and its proof, p. 12, which states the strong deformation retraction; the homotopy equivalence above is not stated there.
