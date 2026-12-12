# Tyson–Fife Target-Pattern Theorem for the Belousov–Zhabotinsky Reaction

In an excitable two-variable Oregonator, trigger waves obey a speed–period dispersion relation, and a local oscillatory pacemaker emits concentric target waves whose period is the pacemaker period and whose speed follows that relation.

Consider the two-variable Oregonator reduction in a planar domain, scaled so that for a small parameter $0<\varepsilon\ll1$

$$
\varepsilon u_t = \varepsilon^2\Delta u + f(u,v), \qquad v_t = \varepsilon^2\delta\,\Delta v + g(u,v),
$$

where $u$ is the scaled autocatalyst (bromous acid) concentration, $v$ the scaled catalyst (oxidized metal ion) concentration, $\delta \ge 0$ a fixed diffusivity ratio, and

$$
f(u,v) = u(1-u) - \phi\, v\,\frac{u-q}{u+q}, \qquad g(u,v) = u - v,
$$

with stoichiometric parameter $\phi>0$ and $0<q\ll1$. In the excitable regime the spatially uniform system has a stable rest state with large-amplitude excursions; in the oscillatory regime it has a stable relaxation limit cycle. The following hold in the formal singular-perturbation limit $\varepsilon\to0$.

(i) Trigger waves and dispersion. Wave fronts and backs are internal layers of width $O(\varepsilon)$ governed by planar fronts of $u'' + c\,u' + f(u,v) = 0$ at the local value of $v$, with speed $c(v)$, and between layers $u$ follows a stable branch $u = h_\pm(v)$ of $f(u,v)=0$ while $v$ evolves by $v_t = g(h_\pm(v),v)$. Periodic plane wave trains of period $T$ exist for $T$ above a minimal period $T_{\min}$ and travel with a speed $C(T)$ given by the dispersion relation obtained by requiring the front and back speeds to match; $C(T)$ increases to the solitary-pulse speed as $T\to\infty$.

(ii) Target patterns. If $v$-independent heterogeneity makes a small disc oscillatory (a pacemaker) inside an excitable medium, with local period $T_p > T_{\min}$, then the pacemaker emits concentric circular wave trains of period $T_p$, speed $C(T_p)$ and wavelength $C(T_p)\,T_p$.

(iii) Curvature correction. A circular front of radius $R$ propagating outward has normal speed $c(v) - \varepsilon/R + O(\varepsilon^2)$, the eikonal correction of [Keener–Tyson Eikonal Curvature Relation for Excitable Waves](keener-tyson-eikonal-curvature.md); in dimensional units this reads $c = c_0 - D/R$ with $D$ the autocatalyst diffusivity.

## Context

Target patterns are the classic visual signature of the Belousov–Zhabotinsky reaction in a dish, and this analysis gave the first quantitative chemical model of their speeds and wavelengths. It established the dispersion relation as the organizing principle for wave trains in excitable chemical media.

## Depends on

- [Keener–Tyson Eikonal Curvature Relation for Excitable Waves](keener-tyson-eikonal-curvature.md)

## Proof depends on

- [Keener–Tyson Eikonal Curvature Relation for Excitable Waves](keener-tyson-eikonal-curvature.md)

## Expansion

The outer problem is the reduced kinetics on the stable branches $u=h_\pm(v)$ of the cubic-like nullcline of $f$, and the inner problem at each layer is the bistable front equation in $u$ with $v$ frozen. A periodic wave train is a closed loop: $v$ decreases along the excited branch between a front and the following back and recovers along the resting branch, and requiring front and back speeds to coincide over one period gives $C(T)$. The pacemaker result follows by matching an inner oscillatory region, which sets the period, to outgoing wave trains in the excitable region, and the curvature correction is the eikonal relation applied to circular fronts. All three parts are formal matched asymptotics; a rigorous version requires existence of the singular wave trains for small $\varepsilon$ via geometric singular perturbation theory, monotonicity of the dispersion relation, and a stability and selection analysis for the pacemaker problem.

## Sources

- [J. J. Tyson and P. C. Fife, Target patterns in a realistic model of the Belousov–Zhabotinskii reaction, J. Chem. Phys. 73 (1980) 2224–2237](https://doi.org/10.1063/1.440418)
