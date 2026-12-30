# Group transport of Rossby wave activity

For a slowly modulated Rossby wave, Eliassen–Palm transport describes propagation across latitude and height. The zonal group speed does not enter this two-component relation.

Use the [linear wave model and density normalization](rossby-wave-activity-source.md) for a small, frictionless, adiabatic disturbance ($S'=0$) on a steady zonal current. Take $G>0$. In this WKB approximation to quasi-geostrophy, variations in the envelope and background occur on scales long compared with the carrier wavelength. Freeze $U,G,N$ at the point of interest. The following exact identity for the frozen model gives the leading WKB transport law.

Fix a real zonal wavenumber $k\ne0$ and period $L=2\pi/|k|$. Let $\omega(l,m)$ be a real $C^1$ frequency on an open neighborhood of a given pair of real transverse wavenumbers. For every $(l,m)$ there, with the same $k,L,U,G,N$ and $f_0$, suppose the carrier $\psi'=\operatorname{Re}(C e^{i\theta})$ with $C\in\mathbb C\setminus\{0\}$ and $\theta=kx+ly+mz-\omega(l,m)t$ solves

$$
(\partial_t+U\partial_x)q'+G\partial_x\psi'=0,
\qquad q'=\left(\partial_x^2+\partial_y^2+\frac{f_0^2}{N^2}\partial_z^2\right)\psi'.
$$

Evaluate $A,F_y,F_z$ from the linked model using averages over $0\le\theta<2\pi$ in the quadratic products. Then

$$
(F_y,F_z)=A\left(\frac{\partial\omega}{\partial l},\frac{\partial\omega}{\partial m}\right),
$$

where the derivatives are taken with the background held fixed.

## Depends on

- [Rossby wave activity with a potential-vorticity source](rossby-wave-activity-source.md)

## Proof depends on

None.

## Sources

- P. H. Haynes, [*Fluid Dynamics of Climate (PHH part)*](https://www.damtp.cam.ac.uk/user/phh1/atmosocean/notes2020-21_lectures11-15_19-24.pdf), Cambridge Part III, 27 November 2020, p. 13, (10.1), and §13.2, pp. 21–23, items (1)–(3), especially the phase-average relation following (13.2). The local operator retains the leading derivatives of the carrier. Both flux and activity include the same constant density factor.
- T. Kinoshita, Y. Tomikawa and K. Sato, [*On the Three-Dimensional Residual Mean Circulation and Wave Activity Flux of the Primitive Equations*](https://www.jstage.jst.go.jp/article/jmsj/88/3/88_3_373/_pdf), J. Meteorol. Soc. Japan 88 (2010), §1, p. 374, left column, second paragraph, for the WKB transport property after zonal averaging. Here the flux has just two entries, northward and upward.
