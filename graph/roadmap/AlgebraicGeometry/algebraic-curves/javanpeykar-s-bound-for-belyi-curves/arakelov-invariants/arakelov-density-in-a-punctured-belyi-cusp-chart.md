# Arakelov density in a punctured Belyi cusp chart

**Lemma (Javanpeykar, Proposition 3.4.3, equation (8)).** Let $\pi\colon Y\to X(2)$ be a Belyi cover with $Y$ of genus $g>0$, and write $Y(2)$ for $X(2)$ with its cusps removed. Let $\Gamma\subseteq\Gamma(2)$ be the inverse image of the finite-index subgroup of $\Gamma(2)/\{\pm I\}$ giving the open cover $\pi^{-1}(Y(2))\cong\Gamma\backslash\mathbb H$. The effective group $\Gamma/\{\pm I\}$ is torsion-free. Let $\mu_{\mathrm{hyp}}$ be the curvature $-1$ hyperbolic area form on the quotient, induced by $i\,d\tau\wedge d\overline{\tau}/(2(\operatorname{Im}\tau)^2)$ on $\mathbb H$. Define $F_\Gamma$ away from the cusps by $\mu=(F_\Gamma/g)\mu_{\mathrm{hyp}}$, where $\mu$ is the Arakelov form.

Let $y$ be a cusp of ramification index $e_y$, set $\kappa=\pi(y)$, and choose $\gamma_\kappa\in\mathrm{SL}_2(\mathbb Z)$ with $\gamma_\kappa(\infty)=\kappa$. For $\tau\in\mathbb H$ put $y_\kappa(\tau)=\operatorname{Im}(\gamma_\kappa^{-1}\tau)$. The base chart $B_\kappa$ is $\kappa$ together with the image in $X(2)$ of $y_\kappa>1/2$, with lifted coordinate $z_\kappa(\tau)=\exp(\pi i\gamma_\kappa^{-1}\tau+\pi/2)$. Take the cusp chart $(V_y,w_y)$ at $y$ over $B_\kappa$, with $w_y$ mapping $V_y$ to the open unit disk and $z_\kappa\circ\pi=w_y^{e_y}$. Write $\mu=iF_y\,dw_y\wedge d\overline{w_y}$ on $V_y$ and use $y_\kappa$ also for the height pulled back to $V_y\setminus\{y\}$. Then on this punctured chart,

$$F_y=\frac{e_y^2}{2g\pi^2y_\kappa^2|w_y|^2}\,F_\Gamma.$$

This follows by substituting the cusp-chart expression for the hyperbolic area form into $\mu=(F_\Gamma/g)\mu_{\mathrm{hyp}}$ and comparing coefficients of $i\,dw_y\wedge d\overline{w_y}$.

## Depends on

- [Belyi covers of the modular curve $X(2)$](../belyi-cover-of-x2.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../arakelov-invariants-of-curves/arakelov-green-function.md)

## Proof depends on

- [Hyperbolic area in a Belyi cusp chart](hyperbolic-area-in-a-belyi-cusp-chart.md)

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, §3.3, equation (7) and Definition 3.3.1; §3.4, cusp coordinates and height on p. 108, Lemma 3.4.2 and its proof, pp. 108–109, and equation (8) in the proof of Proposition 3.4.3, p. 109.
