# Sncd-model and its Berkovich skeleton

Let $R$ be a complete discrete valuation ring with residue field $k$, fraction field $K$ and surjective normalized valuation $v_K$, and let $X$ be a connected regular $K$-scheme of finite type with function field $K(X)$ and [Berkovich analytification](../berkovich-spaces/berkovich-analytification-of-schemes.md) $X^{\mathrm{an}}$.

An **$R$-model** of $X$ is a normal flat separated $R$-scheme of finite type $\mathcal X$ together with an isomorphism $\mathcal X_K\cong X$. It is an **sncd-model** if $\mathcal X$ is regular and its special fiber $\mathcal X_k=\sum_{i\in I}N_iE_i$ is a divisor with strict normal crossings, not necessarily reduced (its components $E_i$ are regular, and at each point of $\mathcal X_k$ the components through it are cut out by part of a regular system of local parameters of $\mathcal X$); neither $X$ nor $\mathcal X$ need be proper. Write $\widehat{\mathcal X}_\eta\subseteq X^{\mathrm{an}}$ for the generic fiber of the $\mathfrak m$-adic completion of $\mathcal X$, with its [reduction map](../skeletons-and-semistable-models/reduction-map-to-special-fiber.md) $\operatorname{red}_{\mathcal X}\colon\widehat{\mathcal X}_\eta\to\mathcal X_k$. For $x\in\widehat{\mathcal X}_\eta$ and a Cartier divisor $D$ on $\mathcal X$ whose support does not contain the image of $x$ in $X$ (for instance any divisor supported on $\mathcal X_k$), with local equation $f$ at $\operatorname{red}_{\mathcal X}(x)$, set $v_x(D)=-\ln|f(x)|$.

**Divisorial points.** If $E$ is an irreducible component of the special fiber of an $R$-model $\mathcal X$ of $X$, the local ring of $\mathcal X$ at the generic point of $E$ is a discrete valuation ring with fraction field $K(X)$. Its valuation, normalized to restrict to $v_K$ on $K$, is the valuation of a point $x_E$ of $X^{\mathrm{an}}$, the **divisorial point** of $(\mathcal X,E)$. A point of $X^{\mathrm{an}}$ is divisorial if it arises in this way from some $R$-model.

**Monomial points.** Let $\mathcal X$ be an sncd-model, let $E_1,\dots,E_r$ be distinct irreducible components of $\mathcal X_k$ with multiplicities $N_1,\dots,N_r$, let $\xi$ be a generic point of $E_1\cap\dots\cap E_r$, and let $z_1,\dots,z_r$ be a regular system of local parameters of $\mathcal O_{\mathcal X,\xi}$ with $E_i=\{z_i=0\}$ near $\xi$. An expansion of $f\in\widehat{\mathcal O}_{\mathcal X,\xi}$ is a sum $f=\sum_{\beta\in\mathbb Z_{\ge0}^r}c_\beta z^\beta$ in which each $c_\beta$ is zero or a unit. For $\alpha\in\mathbb R_{\ge0}^r$ with $\alpha_1N_1+\dots+\alpha_rN_r=1$, the **monomial point** of $(\mathcal X,(E_1,\dots,E_r),\xi)$ and $\alpha$ is the point of $X^{\mathrm{an}}$ whose valuation is the real valuation $v_\alpha$ of $K(X)$ with $v_\alpha(f)=\min\{\alpha\cdot\beta: c_\beta\ne0\}$ for every nonzero $f\in\mathcal O_{\mathcal X,\xi}$ and every expansion of $f$.

**Berkovich skeleton.** The points of the geometric realization $|\Delta(\mathcal X_k)|$ of the dual complex of $(\mathcal X_k)_{\mathrm{red}}$ are the pairs $(\xi,w)$ with $\xi$ a generic point of an intersection of $r\ge1$ distinct components of $\mathcal X_k$, $\Psi(\xi)$ the set of components through $\xi$, and $w\in\mathbb R_{>0}^{\Psi(\xi)}$ with $\sum_iw_i=1$. The map $\operatorname{Sk}_{\mathcal X}\colon|\Delta(\mathcal X_k)|\to X^{\mathrm{an}}$ sends $(\xi,w)$ to the monomial point of $(\mathcal X,(E_i)_{i\in\Psi(\xi)},\xi)$ and $\alpha_i=w_i/N_i$. Its image $\operatorname{Sk}(\mathcal X)\subseteq\widehat{\mathcal X}_\eta$, with the subspace topology, is the **Berkovich skeleton** of $\mathcal X$. The **open face** of $\xi$ is the image of the pairs $(\xi,w)$, and its **closed face** is the image of the closed simplex of $\xi$ in $|\Delta(\mathcal X_k)|$.

**Retraction.** For $x\in\widehat{\mathcal X}_\eta$, let $E_1,\dots,E_r$ be the components of $\mathcal X_k$ through $\operatorname{red}_{\mathcal X}(x)$ and $\xi$ the generic point of the connected component of $E_1\cap\dots\cap E_r$ containing $\operatorname{red}_{\mathcal X}(x)$. Then $\rho_{\mathcal X}(x)$ is the monomial point of $(\mathcal X,(E_1,\dots,E_r),\xi)$ and $\alpha_i=v_x(E_i)$. This defines $\rho_{\mathcal X}\colon\widehat{\mathcal X}_\eta\to\operatorname{Sk}(\mathcal X)$.

## Depends on

- [Berkovich analytification of a scheme of locally finite type](../berkovich-spaces/berkovich-analytification-of-schemes.md)
- [Admissible formal model and Raynaud generic fiber](../skeletons-and-semistable-models/admissible-formal-model-and-generic-fiber.md)
- [Reduction map to the special fiber](../skeletons-and-semistable-models/reduction-map-to-special-fiber.md)

## Proof depends on

None.

## Expansion

- Prove that the generic fiber $\widehat{\mathcal X}_\eta$ of the $\mathfrak m$-adic completion of $\mathcal X$ is canonically a compact analytic domain of $X^{\mathrm{an}}$ (stated without proof in Mustață and Nicaise, 2015, §2.2.2, p. 369).
- Prove that every element of $\widehat{\mathcal O}_{\mathcal X,\xi}$ has such an expansion (Mustață and Nicaise, 2015, Proposition 2.4.4(i) and Lemma 2.4.3 with their proofs, pp. 372–373).
- Prove that the associated graded ring of $\widehat{\mathcal O}_{\mathcal X,\xi}$ is the polynomial ring over its residue field in the classes of $z_1,\dots,z_r$ (used without proof in Mustață and Nicaise, 2015, proof of Proposition 2.4.4, p. 373, citing Grothendieck, 1964, *Éléments de géométrie algébrique IV (première partie)*, 17.1.1).
- Prove that $\min\{\alpha\cdot\beta:c_\beta\ne0\}$ does not depend on the expansion of $f$, so that it determines at most one function $v_\alpha$ on $K(X)^\times$, and that $v_\alpha(\pi)=1$ for a uniformizer $\pi$ of $R$ (Mustață and Nicaise, 2015, proof of Proposition 2.4.4, pp. 373–374).
- Prove that $v_\alpha$ is a valuation of $K(X)$ (stated without proof in Mustață and Nicaise, 2015, proof of Proposition 2.4.4, p. 374).
- Prove that $v_\alpha$ does not depend on the choice of $z_1,\dots,z_r$ (stated without proof in Mustață and Nicaise, 2015, proof of Proposition 2.4.4, p. 374).

## Sources

- Mircea Mustață and Johannes Nicaise, *Weight functions on non-Archimedean analytic spaces and the Kontsevich–Soibelman skeleton*, Algebraic Geometry 2 (2015), no. 3, 365–404 ([doi:10.14231/AG-2015-016](https://doi.org/10.14231/AG-2015-016)), §2.2.1, p. 369, §§2.2.3 and 2.2.5, p. 370, §§2.4.1–2.4.7, pp. 371–375, and §§3.1.2–3.1.5, pp. 376–377.
