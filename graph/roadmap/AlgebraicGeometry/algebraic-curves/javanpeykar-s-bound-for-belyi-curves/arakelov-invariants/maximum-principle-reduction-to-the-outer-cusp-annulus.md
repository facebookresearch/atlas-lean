# Maximum-principle reduction to the outer cusp annulus

**Lemma (Javanpeykar, proof of Proposition 3.4.3).** Let $y$ be a cusp of a Belyi cover $\pi\colon Y\to X(2)$ with $Y$ of positive genus, and let $\kappa=\pi(y)$ and $e_y$ be the ramification index at $y$. Choose $\gamma_\kappa\in\mathrm{SL}_2(\mathbb Z)$ with $\gamma_\kappa(\infty)=\kappa$, and set $y_\kappa(\tau)=\operatorname{Im}(\gamma_\kappa^{-1}\tau)$ for $\tau\in\mathbb H$. Let $(V_y,w_y)$ be the cusp chart at $y$ over the base chart consisting of $\kappa$ and the image in $X(2)$ of $y_\kappa>1/2$. Here $w_y$ maps $V_y$ to the open unit disk and $z_\kappa\circ\pi=w_y^{e_y}$ for the lifted base coordinate $z_\kappa(\tau)=\exp(\pi i\gamma_\kappa^{-1}\tau+\pi/2)$. Write the Arakelov form as $\mu=iF_y\,dw_y\wedge d\overline{w_y}$ on $V_y$. Let $V_y(2)$ be the inner cusp disk consisting of $y$ and the points of $V_y\setminus\{y\}$ where the pulled-back height $y_\kappa$ is greater than $2$. If $F_y$ is subharmonic on all of $V_y$, then

$$\sup_{V_y}F_y=\sup_{V_y\setminus V_y(2)}F_y.$$

The relation $|w_y|^{e_y}=\exp(\pi/2-\pi y_\kappa)$ on the punctured chart puts the inner disk at radius $\exp(-3\pi/(2e_y))<1$ in the $w_y$ coordinate. Its closure is thus compact in $V_y$, and its boundary lies in $V_y\setminus V_y(2)$. The maximum principle bounds the supremum on the inner disk by the supremum on its boundary, so adding the inner disk does not increase the supremum.

## Depends on

- [Belyi covers of the modular curve $X(2)$](../belyi-cover-of-x2.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../arakelov-invariants-of-curves/arakelov-green-function.md)

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, §3.4, normalized cusp height and cusp coordinates, p. 108, the coordinate relation in the proof of Lemma 3.4.2, pp. 108–109, and the maximum-principle step in the proof of Proposition 3.4.3, p. 109.
