# Apsidal advance of a bound Schwarzschild orbit

A bound non-circular timelike orbit with semi-latus rectum $p$ and eccentricity $e$ advances its periapsis per radial period by exactly $\Phi - 2\pi$ with $\Phi = 2\int_0^\pi(1-2\mu(3+e\cos\chi))^{-1/2}d\chi$, $\mu = M/p$; to leading order this is $6\pi M/p$, or $6\pi GM/(c^2a(1-e^2))$ in SI units with $a = p/(1-e^2)$.

Let an orbit of [the orbit equation](timelike-orbit-equation-in-the-schwarzschild-field.md) with $L\ne0$ oscillate between turning radii $2M<r_-<r_+$. Define $p$ and $e\in(0,1)$ by $2/p = 1/r_-+1/r_+$ and $e = (r_+-r_-)/(r_++r_-)$, put $\mu = M/p$, and let $\Phi > 0$ be the change of $\varphi$ from one periapsis ($r = r_-$) to the next, measured in the direction of motion (the increase of $\varphi$ when $L > 0$, its decrease when $L < 0$). Then $2\mu(3+e)<1$ and

$$\Phi = 2\int_0^\pi\frac{d\chi}{\sqrt{1-2\mu(3+e\cos\chi)}} = 2\pi + 6\pi\mu + \frac{3\pi}{2}(18+e^2)\mu^2 + O(\mu^3),$$

as $\mu\to0$ at fixed $e$. The same leading term arises for $e\to0$ from small radial oscillations about a circular orbit of radius $r>6M$, whose apsidal angle is $2\pi/\sqrt{1-6M/r}$.

**Scope.** $\varphi$ is the Schwarzschild angle, so the advance is relative to directions fixed at infinity. The result is for a test particle in the exact Schwarzschild field: the finite mass of the orbiting body, the oblateness of the central body, frame dragging and other bodies are outside it; at first post-Newtonian order a finite mass ratio replaces $M$ by the total mass.

## Depends on

- [Orbit equation for timelike geodesics in the Schwarzschild exterior](timelike-orbit-equation-in-the-schwarzschild-field.md)

## Proof depends on

- [Orbit equation for timelike geodesics in the Schwarzschild exterior](timelike-orbit-equation-in-the-schwarzschild-field.md)

## Expansion

The first-order equation has a cubic right side $2M(u-u_1)(u_2-u)(u_3-u)$ with $u_1 = 1/r_+$, $u_2 = 1/r_-$, and the sum of roots $1/(2M)$, so $u_3 = 1/(2M)-2/p$, and $u_3>u_2$ gives $2\mu(3+e)<1$. On the outgoing arc, $u=(1+e\cos\chi)/p$ decreases from $u_2$ to $u_1$ as $\chi$ increases from $0$ to $\pi$. For $0<\chi<\pi$, $du/\sqrt{(u-u_1)(u_2-u)}=-d\chi$. Reversing the limits gives the positive half-period integral from $0$ to $\pi$, with $2M(u_3-u)=1-2\mu(3+e\cos\chi)$. Expanding $(1-x)^{-1/2} = 1+x/2+3x^2/8+O(x^3)$ and averaging over $\chi$ gives the series. The circular limit uses the radial and angular frequencies of nearby orbits, $\omega_r^2 = \omega_\varphi^2(1-6M/r)$.

## Sources

- A. Tucker and C. M. Will, "Pericenter advance in general relativity: comparison of approaches at high post-Newtonian orders", *Classical and Quantum Gravity* 36 (2019) 115001, [arXiv:1809.05163v2](https://arxiv.org/abs/1809.05163v2), §2.1, Eqs. (13) and (16)–(21): turning points $p/(1 \pm e)$, the substitution $r = p/(1 + e\cos\chi)$, the exact integral (18) and its expansion (21), whose $\mu^2$ coefficient is $(3\pi/2)(18 + e^2)$, [doi:10.1088/1361-6382/ab1c53](https://doi.org/10.1088/1361-6382/ab1c53).
- A. Einstein, Erklärung der Perihelbewegung des Merkur aus der allgemeinen Relativitätstheorie, *Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften* (Berlin), 1915, 831–839.
- A. Einstein, Die Grundlage der allgemeinen Relativitätstheorie, *Annalen der Physik* 354 (1916) 769–822, [doi:10.1002/andp.19163540702](https://doi.org/10.1002/andp.19163540702).
- S. M. Carroll, Lecture Notes on General Relativity (1997), [arXiv:gr-qc/9712019v1](https://arxiv.org/abs/gr-qc/9712019v1), chapter on the Schwarzschild solution.
- D. Tong, [*General Relativity*](https://www.damtp.cam.ac.uk/user/tong/gr/gr.pdf), Cambridge Part III lecture notes (2019), §1.3.3, Eqs. (1.47)–(1.49): the leading-order shift $6\pi G^2M^2/(l^2c^2)$, equal to $6\pi GM/(c^2 p)$.
