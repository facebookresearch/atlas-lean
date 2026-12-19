# Wagner Parabolic Oxidation Rate Law

For a compact oxide scale growing by coupled transport of ions and electrons, with local equilibrium at both interfaces, electroneutrality and zero net current, the growth flux is inversely proportional to the scale thickness, so the thickness squared grows linearly in time.

Let a planar, compact, uniform oxide scale occupy $0<\xi<x(t)$ between metal ($\xi=0$) and gas ($\xi=x(t)$), with $x(0)=x_0\ge0$. Its mobile species are cations of charge number $z_c>0$, oxide anions of charge number $z_a=-2$, and electrons, with partial conductivities $\sigma_c,\sigma_a,\sigma_e>0$, total conductivity $\sigma=\sigma_c+\sigma_a+\sigma_e$ and transference numbers $t_k=\sigma_k/\sigma$. Assume:

1. each molar flux obeys $j_k=-\frac{\sigma_k}{z_k^2F^2}\,\partial_\xi\eta_k$, where $\eta_k$ is the electrochemical potential (no cross-coefficients, no space charge);
2. zero net current $\sum_kz_kFj_k=0$, local equilibria $\mu_{\mathrm M}=\eta_c+z_c\eta_e$, $\mu_{\mathrm O}=\eta_a-2\eta_e$ and $\mu_{\mathrm M}+\tfrac{z_c}{2}\mu_{\mathrm O}=\text{const}$ inside the scale, so all $\sigma_k$ are continuous positive functions of the oxygen chemical potential $\mu_{\mathrm O}$ alone;
3. interfacial equilibrium fixes $\mu_{\mathrm O}(0,t)=\mu_{\mathrm O}^{(i)}$ and $\mu_{\mathrm O}(x(t),t)=\mu_{\mathrm O}^{(o)}$ with $\mu_{\mathrm O}^{(i)}<\mu_{\mathrm O}^{(o)}$ independent of $t$;
4. quasi-steady transport: at each $t$ the equivalent flux $J=z_cj_c+z_aj_a$ (outward cations plus inward anions, both counted positively, in equivalents per unit area and time) is independent of $\xi$, and $dx/dt=V_{eq}J$ with $V_{eq}>0$ the oxide volume per equivalent.

Then

$$
J(t)=\frac{k_r}{x(t)},\qquad k_r=\frac{1}{2F^2}\int_{\mu_{\mathrm O}^{(i)}}^{\mu_{\mathrm O}^{(o)}}t_e\,(t_c+t_a)\,\sigma\,d\mu_{\mathrm O}>0,
$$

so with $k=V_{eq}k_r$,

$$
x\,\frac{dx}{dt}=k,\qquad x(t)^2=x_0^2+2kt\quad(t\ge0).
$$

## Context

Wagner's theory is the foundational quantitative model of high-temperature oxidation and tarnishing, expressing the parabolic rate constant through measurable ionic and electronic conductivities of the scale.

## Depends on

None.

## Proof depends on

None.

## Expansion

Zero current gives $\sum_k(\sigma_k/z_k)\partial_\xi\eta_k=0$; combining it with the local equilibria eliminates the electron electrochemical potential and expresses each ionic gradient through $\partial_\xi\mu_{\mathrm O}$, e.g. for cations $\partial_\xi\eta_c=-\frac{z_c}{2}\frac{\sigma_e}{\sigma}\partial_\xi\mu_{\mathrm O}$ when $\sigma_a=0$, and in general $J=\frac{1}{2F^2}t_e(t_c+t_a)\sigma\,\partial_\xi\mu_{\mathrm O}$. Since $J$ is independent of $\xi$ and the integrand is a positive continuous function of $\mu_{\mathrm O}$, $\mu_{\mathrm O}$ is strictly monotone in $\xi$ and integration over $[0,x(t)]$ with the change of variables $\xi\mapsto\mu_{\mathrm O}$ gives $Jx=k_r$. Then $x\,dx/dt=V_{eq}k_r$ integrates to the parabolic law. Key sub-lemmas: the algebraic elimination in the three-carrier case, and the change-of-variables argument justifying integration in $\mu_{\mathrm O}$; the quasi-steady approximation and local equilibrium are modeling hypotheses.

## Sources

- [A. Atkinson, Transport processes during the growth of oxide films at elevated temperature, Rev. Mod. Phys. 57 (1985) 437–470](https://doi.org/10.1103/RevModPhys.57.437)
