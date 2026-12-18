# Maxwell–Stefan Reciprocity and Positivity of the Fick Diffusion Matrix

In an ideal $n$-component mixture, symmetric positive Maxwell–Stefan diffusivities make the friction matrix symmetric positive semidefinite with kernel the equal-velocity direction, so the Fick matrix is similar to a symmetric positive definite matrix and entropy production is nonnegative.

Let $n\ge2$, let $x=(x_1,\dots,x_n)$ be mole fractions with $x_i>0$ and $\sum_ix_i=1$, let $c>0$ be the total molar concentration, and let $\mathcal{D}_{ij}=\mathcal{D}_{ji}>0$ for $i\ne j$ be the Maxwell–Stefan diffusivities. Define the friction matrix $\Delta\in\mathbb{R}^{n\times n}$ by

$$
\Delta_{ij}=-\frac{x_ix_j}{\mathcal{D}_{ij}}\ (i\ne j),\qquad \Delta_{ii}=\sum_{k\ne i}\frac{x_ix_k}{\mathcal{D}_{ik}} ,
$$

so that the Maxwell–Stefan relations for species velocities $v_i$ and driving forces $d_i=x_i\nabla\mu_i/(RT)$ (isothermal, isobaric) read $-d_i=\sum_j\Delta_{ij}v_j$. Let $\mathbf 1=(1,\dots,1)$ and $V_0=\{w\in\mathbb{R}^n:\sum_iw_i=0\}$. Then:

(i) $\Delta$ is symmetric and positive semidefinite, with

$$
w^{\mathsf T}\Delta w=\frac12\sum_{i\ne j}\frac{x_ix_j}{\mathcal{D}_{ij}}(w_i-w_j)^2 ,
$$

and $\ker\Delta=\mathrm{span}(\mathbf 1)$; hence $-d=\Delta v$ is solvable exactly when $d\in V_0$ (which holds by the Gibbs–Duhem relation), with $v$ unique up to adding a multiple of $\mathbf 1$.

(ii) For an ideal mixture $d_i=\nabla x_i$. The diffusion fluxes relative to the molar-average velocity, $J_i=cx_i(v_i-\sum_kx_kv_k)$, then satisfy $J=-cM\nabla x$ with $M=S\Delta^+$ on $V_0$, where $S=\mathrm{diag}(x)-xx^{\mathsf T}$ and $\Delta^+$ is the Moore–Penrose inverse. Both $S$ and $\Delta^+$ map $V_0$ to itself and are symmetric positive definite on $V_0$, so $M|_{V_0}$ is similar to the symmetric positive definite operator $S^{1/2}\Delta^+S^{1/2}$ on $V_0$. Consequently the $(n-1)\times(n-1)$ Fick matrix, which represents $M|_{V_0}$ in the coordinates $(w_1,\dots,w_{n-1})$, is diagonalizable with real positive eigenvalues.

(iii) The entropy production density $\sigma_s=-cR\sum_iv_i\cdot d_i$ equals $cR\sum_\alpha v^{(\alpha)\mathsf T}\Delta v^{(\alpha)}\ge0$, summing over Cartesian components $\alpha$, with equality if and only if all species velocities coincide.

## Context

The Maxwell–Stefan equations are the standard constitutive law for multicomponent diffusion in gases, liquids and membranes; the positivity of the Fick matrix guarantees that the resulting cross-diffusion systems are parabolic and dissipative.

## Depends on

None.

## Proof depends on

None.

## Expansion

The quadratic-form identity follows by expanding $\sum_{i,j}\Delta_{ij}w_iw_j$ and symmetrizing; since every $x_ix_j/\mathcal{D}_{ij}$ is positive, the form vanishes only when all $w_i$ are equal, which identifies the kernel, and the range of the symmetric matrix $\Delta$ is $\mathbf 1^\perp=V_0$. The identity $J=cX(I-\mathbf 1x^{\mathsf T})v$ with $X=\mathrm{diag}(x)$ and $X(I-\mathbf 1x^{\mathsf T})=S$, together with $v=-\Delta^+d+\alpha\mathbf 1$ and $S\mathbf 1=0$, gives $M=S\Delta^+$; $S$ is the covariance form $w^{\mathsf T}Sw=\sum x_iw_i^2-(\sum x_iw_i)^2$, positive on $V_0$, with $S\mathbf 1=0$. The product of two symmetric positive definite operators is similar to $S^{1/2}\Delta^+S^{1/2}$, which is symmetric positive definite. Prerequisites are the Moore–Penrose inverse of a symmetric matrix restricted to its range, square roots of positive operators on a subspace, and the thermodynamic Gibbs–Duhem relation; for nonideal mixtures the thermodynamic factor matrix must be added and positivity then requires thermodynamic stability.

## Sources

- [V. Giovangigli, Multicomponent Flow Modeling, Birkhäuser (1999), Ch. 7](https://doi.org/10.1007/978-1-4612-1580-6)
- [R. Krishna, J. A. Wesselingh, The Maxwell-Stefan approach to mass transfer, Chem. Eng. Sci. 52 (1997) 861–911](https://doi.org/10.1016/S0009-2509%2896%2900458-7)
