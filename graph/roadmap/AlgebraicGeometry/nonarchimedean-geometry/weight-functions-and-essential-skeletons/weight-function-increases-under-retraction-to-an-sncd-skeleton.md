# Retraction to an sncd skeleton never increases the weight

Let $R$ be a complete discrete valuation ring whose residue field has characteristic $0$, with fraction field $K$. Let $X$ be a connected smooth separated $K$-scheme of finite type, let $m\ge1$, let $\omega$ be a nonzero regular $m$-pluricanonical form on $X$, and let $\operatorname{wt}_\omega\colon X^{\mathrm{an}}\to\mathbb R\cup\{+\infty\}$ be its [weight function](weight-function-of-a-pluricanonical-form.md). Then:

1. $\operatorname{wt}_\omega$ is lower semicontinuous;
2. for every [sncd-model](sncd-model-and-its-berkovich-skeleton.md) $\mathcal X$ of $X$ and every $x\in\operatorname{Sk}(\mathcal X)$, $\operatorname{wt}_\omega(x)=v_x\bigl(\operatorname{div}_{\mathcal X}(\omega)+m(\mathcal X_k)_{\mathrm{red}}\bigr)$; at divisorial points this value is the [weight of $\omega$](weight-of-a-pluricanonical-form-at-a-divisorial-point.md);
3. for every sncd-model $\mathcal X$ of $X$ and every $x\in\widehat{\mathcal X}_\eta$, $\operatorname{wt}_\omega(x)\ge\operatorname{wt}_\omega(\rho_{\mathcal X}(x))$, with equality if and only if $x\in\operatorname{Sk}(\mathcal X)$.

## Depends on

- [Sncd-model and its Berkovich skeleton](sncd-model-and-its-berkovich-skeleton.md)
- [Weight of a pluricanonical form at a divisorial point](weight-of-a-pluricanonical-form-at-a-divisorial-point.md)
- [Weight function of a pluricanonical form on the Berkovich analytification](weight-function-of-a-pluricanonical-form.md)

## Proof depends on

- [Piecewise affinity of the weight function on a proper sncd skeleton](piecewise-affinity-of-the-weight-function-on-a-proper-sncd-skeleton.md)

## Expansion

- Prove that, for a smooth proper $X$, a proper sncd-model $\mathcal X$ of $X$, a nonzero rational $m$-pluricanonical form $\omega$ and a divisorial point $x\in\operatorname{Sk}(\mathcal X)$, $\operatorname{wt}_{\mathcal X,\omega}(x)$ equals the weight of $\omega$ at $x$ (Mustață and Nicaise, 2015, Proposition 4.4.4(i) and its proof, pp. 386–387).
- Prove that, in that setting, for a divisorial point $x\in X^{\mathrm{an}}$ with $\operatorname{red}_{\mathcal X}(x)$ outside the closure of the polar locus of $\omega$, the weight of $\omega$ at $x$ is at least $\operatorname{wt}_{\mathcal X,\omega}(\rho_{\mathcal X}(x))$, with equality if and only if $x\in\operatorname{Sk}(\mathcal X)$ (Mustață and Nicaise, 2015, Proposition 4.4.4(ii) and its proof, pp. 386–387).
- Prove that, in that setting, for a proper sncd-model $\mathcal Y$ of $X$ and $y\in\operatorname{Sk}(\mathcal Y)$ with $\operatorname{red}_{\mathcal X}(y)$ outside the closure of the polar locus of $\omega$, $\operatorname{wt}_{\mathcal Y,\omega}(y)\ge\operatorname{wt}_{\mathcal X,\omega}(\rho_{\mathcal X}(y))$, with equality only if $y\in\operatorname{Sk}(\mathcal X)$ (Mustață and Nicaise, 2015, Proposition 4.4.4(iii) and its proof, pp. 387–388).
- Prove that for sncd-models $\mathcal X,\mathcal Y$ of $X$ and a piecewise affine function $f$ on a subset $U$ of $\operatorname{Sk}(\mathcal X)$, with integer coefficients in the coordinates $w_i/N_i$ on each piece, $f\circ\rho_{\mathcal X}$ is piecewise affine in the same sense on $\rho_{\mathcal X}^{-1}(U)\cap\operatorname{Sk}(\mathcal Y)$ (stated without proof in Mustață and Nicaise, 2015, Proposition 3.2.3, p. 380).
- Prove that, in that setting, $\operatorname{wt}_{\mathcal X,\omega}(x)=\operatorname{wt}_{\mathcal Y,\omega}(x)$ for every proper sncd-model $\mathcal Y$ of $X$ and every $x\in\operatorname{Sk}(\mathcal X)\cap\operatorname{Sk}(\mathcal Y)$ (Mustață and Nicaise, 2015, Proposition 4.4.4(iv) and its proof, pp. 387–388).
- Prove that for a smooth compactification $\overline X$ of $X$ with the property on the [weight function page](weight-function-of-a-pluricanonical-form.md) and a point $x\in X^{\mathrm{an}}$, every proper $R$-model of $\overline X$ is dominated by a proper sncd-model of $\overline X$ with an open subscheme $\mathcal X$ that is an sncd-model of $X$ such that $\widehat{\mathcal X}_\eta$ is a neighborhood of $x$, with $x\in\operatorname{Sk}(\mathcal X)$ when $x$ is monomial (Mustață and Nicaise, 2015, Proposition 4.5.2 and its proof, p. 388).
- Prove that, under that property, every sncd-model $\mathcal X$ of $X$ is an open subscheme of a proper sncd-model of $\overline X$ (stated without proof in Mustață and Nicaise, 2015, proof of Proposition 4.5.3, p. 388).
- Prove that if $h\colon\mathcal X'\to\mathcal X$ is a morphism of sncd-models of $X$, then $\widehat{\mathcal X'}_\eta\subseteq\widehat{\mathcal X}_\eta$ (stated without proof in Mustață and Nicaise, 2015, proof of Proposition 3.1.7, p. 378).
- Prove that if $h\colon\mathcal X'\to\mathcal X$ is a proper morphism of sncd-models of $X$ and $\xi$ is a point of $\mathcal X$, then $\mathcal O_{\mathcal X,\xi}$ is the ring of regular functions on $\mathcal X'\times_{\mathcal X}\operatorname{Spec}\mathcal O_{\mathcal X,\xi}$ (stated without proof in Mustață and Nicaise, 2015, proof of Proposition 3.1.7, p. 379).
- Prove that, for such $h$, $\rho_{\mathcal X}\circ\rho_{\mathcal X'}=\rho_{\mathcal X}$ on $\widehat{\mathcal X'}_\eta$, and if $h$ is proper then $\widehat{\mathcal X'}_\eta=\widehat{\mathcal X}_\eta$ and $\operatorname{Sk}(\mathcal X)\subseteq\operatorname{Sk}(\mathcal X')$ (Mustață and Nicaise, 2015, Proposition 3.1.7 and its proof, pp. 378–379).
- Prove that $\rho_{\mathcal X}\colon\widehat{\mathcal X}_\eta\to\operatorname{Sk}(\mathcal X)$ is continuous and restricts to the identity on $\operatorname{Sk}(\mathcal X)$ (stated without proof in Mustață and Nicaise, 2015, §3.1.5, p. 377).
- Prove that if $\widehat{\mathcal X}_\eta$ is a neighborhood of $x$, then $\operatorname{wt}_\omega(x)$ is the supremum of $\operatorname{wt}_\omega(\rho_{\mathcal X'}(x))$ over the proper morphisms of sncd-models $\mathcal X'\to\mathcal X$ (stated without proof in Mustață and Nicaise, 2015, proof of Proposition 4.5.5(i), p. 389).
- Prove that for an sncd-model $\mathcal X$ of $X$ and $x\in\widehat{\mathcal X}_\eta\setminus\operatorname{Sk}(\mathcal X)$ there is a proper morphism of sncd-models $\mathcal Y\to\mathcal X$ with $\operatorname{red}_{\mathcal Y}(x)\ne\operatorname{red}_{\mathcal Y}(\rho_{\mathcal X}(x))$ (stated without proof in Mustață and Nicaise, 2015, proof of Proposition 4.5.5(iii), pp. 389–390).
- Prove that if $\mathcal X'\to\mathcal Y$ is obtained by blowing up the closure of $\{\operatorname{red}_{\mathcal Y}(x)\}$ and resolving singularities, then $\operatorname{red}_{\mathcal Y}(\rho_{\mathcal X'}(x))$ lies in the closure of $\{\operatorname{red}_{\mathcal Y}(x)\}$ (stated without proof in Mustață and Nicaise, 2015, proof of Proposition 4.5.5(iii), p. 390).

## Sources

- Mircea Mustață and Johannes Nicaise, *Weight functions on non-Archimedean analytic spaces and the Kontsevich–Soibelman skeleton*, Algebraic Geometry 2 (2015), no. 3, 365–404 ([doi:10.14231/AG-2015-016](https://doi.org/10.14231/AG-2015-016)), Proposition 4.5.5 (i)–(iii) and its proof, pp. 389–390.
