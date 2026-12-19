# McClain Two-Photon Polarization Ratio

For an isotropic sample, rotationally averaged two-photon absorption is a fixed linear combination of three invariants of the two-photon tensor; for two identical photons the circular-to-linear ratio equals $3/2$ for non-totally-symmetric transitions and is below $3/2$ exactly when the tensor trace is nonzero.

Let $S=(S_{ab})_{a,b=1}^3$ be the complex two-photon transition tensor in the molecular frame and let $\lambda,\mu\in\mathbb{C}^3$ be unit polarization vectors of the two photons. The orientation-averaged probability $\delta=\langle|\lambda_i\mu_jS'_{ij}|^2\rangle_{SO(3)}$, with $S'$ the lab-frame tensor, satisfies

$$
30\,\delta=F\delta_F+G\delta_G+H\delta_H,\qquad \delta_F=\sum_{a,b}S_{aa}\overline{S_{bb}},\quad \delta_G=\sum_{a,b}S_{ab}\overline{S_{ab}},\quad \delta_H=\sum_{a,b}S_{ab}\overline{S_{ba}},
$$

where, with $A=|\lambda\cdot\mu|^2$ and $B=|\lambda\cdot\bar\mu|^2$ (bilinear dot product),

$$
F=4A-1-B,\qquad G=4-A-B,\qquad H=4B-1-A .
$$

For two identical photons from one beam, $S$ is symmetric, so $\delta_H=\delta_G$. Linear polarization ($\lambda=\mu$ real) gives $30\delta_{\mathrm{lin}}=2\delta_F+4\delta_G$; circular polarization ($\lambda=\mu=(1,i,0)/\sqrt2$) gives $30\delta_{\mathrm{cir}}=-2\delta_F+6\delta_G$. Hence, whenever $S\neq 0$,

$$
\Omega=\frac{\delta_{\mathrm{cir}}}{\delta_{\mathrm{lin}}}=\frac{3\delta_G-\delta_F}{\delta_F+2\delta_G}\in\left[0,\tfrac32\right],
$$

with $\Omega=3/2$ if and only if $\operatorname{tr}S=0$. If the product of the initial and final state symmetries contains no totally symmetric component, then $\operatorname{tr}S=0$ and $\Omega=3/2$; for a totally symmetric transition, $\Omega<3/2$ precisely when $\operatorname{tr}S\neq 0$.

## Context

The polarization ratio lets two-photon spectroscopy of liquids and gases assign excited-state symmetries without oriented samples, including states that are dark in one-photon absorption.

## Depends on

None.

## Proof depends on

None.

## Expansion

Insert the isotropic fourth-rank average $\langle l_{i\alpha}l_{j\beta}l_{k\gamma}l_{l\delta}\rangle=\tfrac1{30}u^{\mathsf T}Mw$, where $u$ and $w$ collect the three pairings of lab and molecular indices and $M$ has $4$ on the diagonal and $-1$ off it. Contracting the lab pairings with $\lambda,\mu,\bar\lambda,\bar\mu$ gives $A$, $1$, $B$, and the molecular pairings give $\delta_F,\delta_G,\delta_H$. The ratio bounds follow from $\delta_F=|\operatorname{tr}S|^2\le 3\delta_G$ by Cauchy-Schwarz and $\delta_F+2\delta_G>0$ for $S\neq0$. The trace is the matrix element of a totally symmetric operator, so it vanishes by symmetry for non-totally-symmetric transitions. Prerequisites are the Haar-measure isotropic tensor averages on $SO(3)$ and second-order perturbative two-photon amplitudes.

## Sources

- W. M. McClain, Excited State Symmetry Assignment Through Polarized Two-Photon Absorption Studies of Fluids, J. Chem. Phys. 55, 2789-2796 (1971), [doi:10.1063/1.1676494](https://doi.org/10.1063/1.1676494)
