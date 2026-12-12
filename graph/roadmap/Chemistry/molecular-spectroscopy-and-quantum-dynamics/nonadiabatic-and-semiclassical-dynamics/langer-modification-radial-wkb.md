# Langer Modification of Radial WKB Theorem

The substitution $r=e^x$ removes the centrifugal singularity of the radial Schroedinger equation and turns $l(l+1)$ into $(l+1/2)^2$, and the radial Bohr-Sommerfeld rule with this Langer-modified centrifugal term reproduces the exact hydrogen and isotropic-oscillator spectra.

**Transformation.** Let $m>0$, $\hbar>0$, $l\in\{0,1,2,\dots\}$, $E\in\mathbb{R}$ and $V\in C^2((0,\infty);\mathbb{R})$. A function $u\in C^2((0,\infty))$ solves the radial equation

$$
-\frac{\hbar^2}{2m}u''(r)+\Bigl[V(r)+\frac{\hbar^2l(l+1)}{2mr^2}\Bigr]u(r)=Eu(r),\qquad r>0,
$$

if and only if $w(x)=e^{-x/2}u(e^x)$, $x\in\mathbb{R}$, solves

$$
-\frac{\hbar^2}{2m}w''(x)+\Bigl[e^{2x}\bigl(V(e^x)-E\bigr)+\frac{\hbar^2(l+\frac12)^2}{2m}\Bigr]w(x)=0 .
$$

The singular point $r=0$ is mapped to $x=-\infty$, and the WKB phase integral of the transformed equation between its turning points equals $\int\sqrt{2m(E-V(r))-\hbar^2(l+\frac12)^2/r^2}\,dr$ between the corresponding radial turning points. Thus WKB for $w$ is radial WKB with $l(l+1)$ replaced by $(l+\frac12)^2$.

**Exact spectra.** Define the Langer-modified radial quantization condition, for $n_r\in\{0,1,2,\dots\}$, by

$$
\int_{r_1}^{r_2}\sqrt{2m\bigl(E-V(r)\bigr)-\frac{\hbar^2(l+\frac12)^2}{r^2}}\,dr=\pi\hbar\Bigl(n_r+\frac12\Bigr),
$$

where $0<\,r_1<\,r_2$ are the two zeros of the integrand. (a) For $V(r)=-k/r$ with $k>0$ and $E<0$ its unique solution is $E=-\frac{mk^2}{2\hbar^2(n_r+l+1)^2}$, the exact hydrogen-like spectrum with principal quantum number $n=n_r+l+1$. (b) For $V(r)=\frac12m\omega^2r^2$ with $\omega>0$ its unique solution is $E=\hbar\omega(2n_r+l+\frac32)$, the exact spectrum of the three-dimensional isotropic oscillator. Without the Langer modification, that is with $l(l+1)$ in place of $(l+\frac12)^2$, neither spectrum is reproduced for every $l$.

## Context

The Langer correction is the standard device for semiclassical treatment of rotating molecules and of radial motion in atom-molecule and molecule-molecule scattering, where it fixes the centrifugal term in semiclassical phase shifts, orbiting resonances and rovibrational levels.

## Depends on

- [WKB Bohr-Sommerfeld Quantization with Maslov Correction](wkb-bohr-sommerfeld-quantization.md)

## Proof depends on

None.

## Expansion

With $u=e^{x/2}w$ and $d/dr=e^{-x}d/dx$ one computes $u''(r)=e^{-3x/2}(w''-w/4)$; substituting and multiplying by $e^{3x/2}$ gives the transformed equation, the constant $\hbar^2/(8m)$ combining with $\hbar^2l(l+1)/(2m)$ to give $\hbar^2(l+\frac12)^2/(2m)$. The phase-integral identity follows from $dx=dr/r$. For the spectra one uses the elementary integrals $\int_{r_1}^{r_2}\sqrt{A+2B/r-C/r^2}\,dr=\pi(B/\sqrt{-A}-\sqrt{C})$ for $A<0<\,B$, $C>0$, and, after $s=r^2$, $\int_{s_1}^{s_2}\sqrt{-as^2+bs-c}\,ds/s=\pi(b/(2\sqrt a)-\sqrt c)$, which give $\pi(mk/\sqrt{-2mE}-\hbar(l+\frac12))$ and $\frac{\pi}{2}(E/\omega-\hbar(l+\frac12))$; solving yields the stated levels. The justification of WKB for the transformed equation uses the one-dimensional Bohr-Sommerfeld theorem on the line, where the transformed potential has two simple turning points. Prerequisites include change of variables in second-order ODEs, contour or substitution evaluation of the two algebraic integrals, and the one-dimensional WKB theorem.

## Sources

- [R. E. Langer, On the Connection Formulas and the Solutions of the Wave Equation, Phys. Rev. 51, 669-676 (1937)](https://doi.org/10.1103/PhysRev.51.669)
