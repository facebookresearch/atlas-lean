# Hyperbolic area in a Belyi cusp chart

**Lemma (Javanpeykar, Lemma 3.4.2).** Let $\pi\colon Y\to X(2)$ be a Belyi cover with $Y$ of positive genus. Let $y$ be a cusp of $Y$, let $\kappa=\pi(y)$, and let $e_y$ be the ramification index at $y$. Choose $\gamma_\kappa\in\mathrm{SL}_2(\mathbb Z)$ with $\gamma_\kappa(\infty)=\kappa$. For $\tau\in\mathbb H$, set $y_\kappa(\tau)=\operatorname{Im}(\gamma_\kappa^{-1}\tau)$. The base cusp chart $B_\kappa$ consists of $\kappa$ and the image in $X(2)$ of the locus $y_\kappa>1/2$, on which the lifted coordinate is $z_\kappa(\tau)=\exp(\pi i\gamma_\kappa^{-1}\tau+\pi/2)$. Let $(V_y,w_y)$ be the cusp chart at $y$ over $B_\kappa$, with $w_y$ mapping $V_y$ to the open unit disk and $z_\kappa\circ\pi=w_y^{e_y}$. Use $y_\kappa$ also for the height pulled back to $V_y\setminus\{y\}$. Let $\mu_{\mathrm{hyp}}$ be the curvature $-1$ hyperbolic area form, induced by $i\,d\tau\wedge d\overline{\tau}/(2(\operatorname{Im}\tau)^2)$ on $\mathbb H$. Then on $V_y\setminus\{y\}$,

$$i\,dw_y\wedge d\overline{w_y}=\frac{2\pi^2y_\kappa^2|w_y|^2}{e_y^2}\,\mu_{\mathrm{hyp}}.$$

On the upper half-plane put $u=\gamma_\kappa^{-1}\tau$. The two coordinate descriptions give $d(z_\kappa\circ\pi)=e_y w_y^{e_y-1}dw_y$ and, in the lifted chart, $dz_\kappa=\pi i z_\kappa\,du$. Taking the wedge products with the conjugate differentials and using $|z_\kappa\circ\pi|=|w_y|^{e_y}$ gives $i\,dw_y\wedge d\overline{w_y}=(\pi^2|w_y|^2/e_y^2)i\,du\wedge d\overline u$. The hyperbolic form is invariant under the coordinate change; in $u$ it is $i\,du\wedge d\overline u/(2y_\kappa^2)$.

## Depends on

- [Belyi covers of the modular curve $X(2)$](../belyi-cover-of-x2.md)

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, §3.4, cusp coordinates and height on p. 108, and Lemma 3.4.2 and its proof, pp. 108–109.
