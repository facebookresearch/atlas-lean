# Derjaguin Approximation

For two spheres of radii $R_1,R_2$ at surface separation $h$, summing a flat-plate interaction energy per unit area over facing surface elements gives, as the radii grow, energy $2\pi R_{\mathrm{eff}}\int_h^\infty W$ and force $2\pi R_{\mathrm{eff}}W(h)$, with $R_{\mathrm{eff}}=R_1R_2/(R_1+R_2)$.

Let $W:[h_0,\infty)\to\mathbb{R}$, $h_0>0$, be the interaction free energy per unit area of two parallel flat half-spaces at separation $D$, and assume $W\in C^1([h_0,\infty))$, $W,W'\in L^1([h_0,\infty))$, and $W(D)\to 0$ as $D\to\infty$. For fixed $r_1,r_2>0$ and scale $\lambda>0$ let $R_i=\lambda r_i$, $r_{\mathrm{eff}}=r_1r_2/(r_1+r_2)$, $\rho_{\max}=\min(R_1,R_2)$, and for $0\leq\rho\leq\rho_{\max}$ let

$$
D_\lambda(\rho;h)=h+R_1-\sqrt{R_1^2-\rho^2}+R_2-\sqrt{R_2^2-\rho^2}
$$

be the gap between the facing spherical caps at lateral distance $\rho$. Define the Derjaguin energy and force

$$
U_\lambda(h)=\int_0^{\rho_{\max}}W(D_\lambda(\rho;h))\,2\pi\rho\,d\rho,\qquad F_\lambda(h)=-\frac{d}{dh}U_\lambda(h).
$$

Then for every $h\geq h_0$,

$$
\lim_{\lambda\to\infty}\frac{U_\lambda(h)}{\lambda}=2\pi r_{\mathrm{eff}}\int_h^\infty W(D)\,dD,\qquad \lim_{\lambda\to\infty}\frac{F_\lambda(h)}{\lambda}=2\pi r_{\mathrm{eff}}W(h).
$$

Thus $F(h)\sim 2\pi R_{\mathrm{eff}}W(h)$; letting $r_2\to\infty$ gives the sphere-plate case $R_{\mathrm{eff}}=R_1$.

## Context

The Derjaguin approximation converts flat-plate interaction laws into forces between curved colloidal particles and underlies the interpretation of surface-force-apparatus and atomic-force-microscope measurements. It is the classical proximity-force approximation also used for Casimir forces.

## Depends on

None.

## Proof depends on

None.

## Expansion

Substitute $s=D_\lambda(\rho;h)-h$, a strictly increasing function of $\rho$, so that $U_\lambda(h)=\int_0^{S_\lambda}W(h+s)\varphi_\lambda(s)\,ds$ with $\varphi_\lambda=2\pi\rho\,d\rho/ds=2\pi\big((R_1^2-\rho^2)^{-1/2}+(R_2^2-\rho^2)^{-1/2}\big)^{-1}$. Then $0\leq\varphi_\lambda\leq 2\pi\lambda r_{\mathrm{eff}}$, and for fixed $s$ one has $\rho=O(\lambda^{1/2})$, so $\varphi_\lambda(s)/\lambda\to 2\pi r_{\mathrm{eff}}$, while $S_\lambda\to\infty$; dominated convergence with the $L^1$ hypothesis gives the energy limit. The force is $-\int_0^{S_\lambda}W'(h+s)\varphi_\lambda(s)\,ds$ by differentiation under the integral, and the same argument with $W'\in L^1$ and $W(\infty)=0$ gives the force limit. Prerequisites are the change of variables for monotone $C^1$ maps, dominated convergence, and differentiation under the integral sign.

## Sources

- B. Derjaguin, Untersuchungen uber die Reibung und Adhasion IV, Kolloid-Z. 69 (1934) 155-164. [doi:10.1007/BF01433225](https://doi.org/10.1007/BF01433225)
- L. R. White, On the Deryaguin approximation for the interaction of macrobodies, J. Colloid Interface Sci. 95 (1983) 286-288. [doi:10.1016/0021-9797(83)90103-0](https://doi.org/10.1016/0021-9797%2883%2990103-0)
