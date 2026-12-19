# Knott–Zoeppritz reflection, transmission and energy-flux partition

A plane P wave striking a welded interface between two elastic solids generates reflected and transmitted P and SV waves that share one horizontal slowness. Their amplitudes are fixed by four continuity conditions, and the vertical energy flux they carry adds up to the incident flux.

Let $z$ point downward. The half-space $z<0$ is a homogeneous isotropic solid with P speed $\alpha_1$, S speed $\beta_1<\alpha_1$ and density $\rho_1$; the half-space $z>0$ has $\alpha_2,\beta_2,\rho_2$. The two are welded at $z=0$, so displacement and the traction $\sigma\,e_z$ are continuous there. Fix $\omega>0$ and a horizontal slowness $p\in[0,1/\alpha_1)$, define the incidence angle by $\sin i_1=p\alpha_1$, and define the vertical slownesses

$$\xi_j=\sqrt{\alpha_j^{-2}-p^2},\qquad \eta_j=\sqrt{\beta_j^{-2}-p^2},\qquad j=1,2,$$

with the branch taking $\mathrm{Im}\ge0$ when the radicand is negative. The incident wave is $\alpha_1(p,0,\xi_1)\,e^{i\omega(px+\xi_1z-t)}$. Each P wave is polarized along its slowness vector $(p,0,q)$, and each SV wave is polarized along $(q,0,-p)$ normalized by its speed. The scattered field consists of reflected P and SV waves in $z<0$ with vertical slownesses $-\xi_1,-\eta_1$ and amplitude coefficients $R_{PP},R_{PS}$, and transmitted P and SV waves in $z>0$ with vertical slownesses $\xi_2,\eta_2$ and coefficients $T_{PP},T_{PS}$.

1. (Generalized Snell's law) Any solution consisting of plane waves that satisfies the interface conditions for all $x$ and $t$ has a common horizontal slowness and frequency, so the angles obey

    $$\frac{\sin i_1}{\alpha_1}=\frac{\sin j_1}{\beta_1}=\frac{\sin i_2}{\alpha_2}=\frac{\sin j_2}{\beta_2}=p.$$

2. (Zoeppritz equations) Continuity of $u_x$, $u_z$, $\sigma_{xz}$ and $\sigma_{zz}$ at $z=0$ is a $4\times4$ linear system for $(R_{PP},R_{PS},T_{PP},T_{PS})$ whose coefficients depend only on $p$ and the six material constants. Whenever its matrix is nonsingular the four coefficients are uniquely determined.

3. (Energy-flux partition) Call a scattered wave propagating if its vertical slowness is real and positive in magnitude. Evanescent waves carry no time-averaged vertical energy flux, and

    $$|R_{PP}|^2+\frac{\rho_1\beta_1\eta_1\beta_1}{\rho_1\alpha_1\xi_1\alpha_1}|R_{PS}|^2\chi_{S1}+\frac{\rho_2\alpha_2\xi_2\alpha_2}{\rho_1\alpha_1\xi_1\alpha_1}|T_{PP}|^2\chi_{P2}+\frac{\rho_2\beta_2\eta_2\beta_2}{\rho_1\alpha_1\xi_1\alpha_1}|T_{PS}|^2\chi_{S2}=1,$$

    where each $\chi\in\{0,1\}$ equals $1$ exactly when the corresponding wave propagates. Since $v\,q\,v=v\cos(\text{angle})$ for a wave of speed $v$, each weight is the ratio of the quantities $\rho v\cos(\text{angle})$ of the scattered and incident waves.

4. (Normal incidence) For $p=0$ there is no mode conversion, $R_{PS}=T_{PS}=0$, and with impedances $Z_j=\rho_j\alpha_j$,

    $$R_{PP}=\frac{Z_2-Z_1}{Z_2+Z_1},\qquad T_{PP}=\frac{2Z_1}{Z_1+Z_2},\qquad R_{PP}^2+\frac{Z_2}{Z_1}T_{PP}^2=1.$$

5. (Other incident waves) For an incident SV wave with $p\in[0,1/\beta_1)$, whenever the $4\times 4$ matrix is nonsingular, the same four continuity conditions uniquely determine $(R_{SP},R_{SS},T_{SP},T_{SS})$, the flux-partition weights divide by the incident vertical shear flux $\rho_1\beta_1^2\eta_1$ instead of $\rho_1\alpha_1^2\xi_1$, and normal incidence ($p=0$) decouples with shear impedances $Z_{S,j}=\rho_j\beta_j$. For an incident SH wave the interface conditions decouple into a $2\times 2$ system for $(R_{SH},T_{SH})$.

## Depends on

- [Snell's law from stationary travel time](../seismic-travel-times-and-snell-s-law/snell-from-stationary.md)
- [Squared P-wave speed of an isotropic elastic solid](../p-and-s-wave-speeds/elastic-p-wave-speed-sq.md)
- [Squared S-wave speed of an isotropic elastic solid](../p-and-s-wave-speeds/elastic-s-wave-speed-sq.md)
- [Helmholtz P- and S-wave decomposition in elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/helmholtz-p-and-s-wave-decomposition-in-elastodynamics.md)

## Proof depends on

- [Helmholtz P- and S-wave decomposition in elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/helmholtz-p-and-s-wave-decomposition-in-elastodynamics.md)
- [Snell's law from stationary travel time](../seismic-travel-times-and-snell-s-law/snell-from-stationary.md)

## Sources

- C. G. Knott, Reflexion and refraction of elastic waves, with seismological applications, *Philosophical Magazine* (5) 48 (1899), pp. 64–97, [DOI:10.1080/14786449908621305](https://doi.org/10.1080/14786449908621305), credited for items 1 to 3, as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §5.2.1, p. 128, §5.2.4, pp. 139–145, and §5.2.5, pp. 145–147 (not read; unverified).
- K. Zoeppritz, Erdbebenwellen VII. VIIb. Über Reflexion und Durchgang seismischer Wellen durch Unstetigkeitsflächen, *Nachrichten von der Königlichen Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse* (1919), pp. 66–84, credited for items 1 and 2, as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §5.2.1, p. 128, and §5.2.4, pp. 139–145 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §5.2.1, p. 128, and §5.2.4, pp. 139–145, for items 1, 2, 4 and 5, §5.2.5, pp. 145–147, for item 3, and §5.2.3, pp. 136–139, for the SH case in item 5 (not read; unverified).
