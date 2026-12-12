# Dzyaloshinskii-Lifshitz-Pitaevskii Theory of van der Waals Forces

The van der Waals free energy per unit area between two dielectric half-spaces across a third medium is a Matsubara sum of logarithms of $1-\Delta_{13}\Delta_{23}e^{-2s_3h}$ built from Fresnel coefficients, and in the nonretarded limit it becomes $-A_{132}/(12\pi h^2)$ with an explicit Hamaker constant.

Let media $1$ and $2$ fill the half-spaces $z<0$ and $z>h$, $h>0$, and medium $3$ fill the slab $0<z<h$. Each medium is homogeneous, isotropic, local and nonmagnetic, with dielectric function $\varepsilon_j(\omega)$ whose values on the imaginary axis satisfy $\varepsilon_j(i\xi)\geq 1$ for $\xi\geq 0$ and $\lvert\varepsilon_j(i\xi)-1\rvert\leq C\min(1,\xi^{-2})$ for some $C$. At temperature $T>0$ let $\xi_n=2\pi nkT/\hbar$, $n\geq 0$, let $\varepsilon_j=\varepsilon_j(i\xi_n)$, and for wavenumber $q\geq 0$ let $s_j=\sqrt{q^2+\varepsilon_j\xi_n^2/c^2}$. Define the transverse-magnetic and transverse-electric reflection coefficients

$$
\Delta_{j3}=\frac{\varepsilon_js_3-\varepsilon_3s_j}{\varepsilon_js_3+\varepsilon_3s_j},\qquad \bar\Delta_{j3}=\frac{s_j-s_3}{s_j+s_3},\qquad j=1,2.
$$

Within macroscopic quantum electrodynamics of linear dielectrics, the $h$-dependent free energy per unit area, normalized to vanish as $h\to\infty$, is

$$
F(h)=\frac{kT}{2\pi}\sum_{n=0}^{\infty}{}'\int_0^\infty q\left[\ln\left(1-\Delta_{13}\Delta_{23}e^{-2s_3h}\right)+\ln\left(1-\bar\Delta_{13}\bar\Delta_{23}e^{-2s_3h}\right)\right]dq,
$$

where the prime gives the $n=0$ term weight $\tfrac12$. In the nonretarded limit $c\to\infty$ at fixed $h$, $F(h)\to-A_{132}/(12\pi h^2)$ with

$$
A_{132}=\frac{3kT}{2}\sum_{n=0}^{\infty}{}'\sum_{m=1}^{\infty}\frac{(\delta_{13,n}\delta_{23,n})^m}{m^3},\qquad \delta_{j3,n}=\frac{\varepsilon_j(i\xi_n)-\varepsilon_3(i\xi_n)}{\varepsilon_j(i\xi_n)+\varepsilon_3(i\xi_n)}.
$$

## Context

Lifshitz theory replaces pairwise-additive Hamaker summation by a many-body continuum theory of dispersion forces, predicting the sign and magnitude of van der Waals interactions in condensed media, including repulsion when $\varepsilon_3$ lies between $\varepsilon_1$ and $\varepsilon_2$. It is the basis of modern Hamaker-constant calculations for colloids, wetting films and Casimir forces.

## Depends on

None.

## Proof depends on

None.

## Expansion

The free energy is $kT$ times the sum over Matsubara frequencies of the logarithm of the mode-condition determinant for electromagnetic modes in the planar three-layer geometry, which factorizes into TM and TE polarizations for each in-plane wavevector; this follows either from the argument principle applied to the mode condition or from the DLP Green-function derivation. Since $\lvert\Delta\rvert,\lvert\bar\Delta\rvert<1$ and $s_3\geq q$, each integral converges, and the decay hypothesis makes the Matsubara sum converge. As $c\to\infty$, $s_j\to q$, $\bar\Delta_{j3}\to 0$ and $\Delta_{j3}\to\delta_{j3,n}$, and dominated convergence applies; the substitution $x=2qh$ and $\int_0^\infty x\ln(1-ae^{-x})dx=-\sum_m a^m/m^3$ for $\lvert a\rvert<1$ produce the Hamaker constant. Prerequisites are the quantization of the electromagnetic field in dispersive dielectrics, the Matsubara representation of the free energy, the argument principle for the mode determinant, and uniform bounds for dominated convergence.

## Sources

- I. E. Dzyaloshinskii, E. M. Lifshitz and L. P. Pitaevskii, The general theory of van der Waals forces, Adv. Phys. 10 (1961) 165-209. [doi:10.1080/00018736100101281](https://doi.org/10.1080/00018736100101281)
