# Dusty-Gas Model for Multicomponent Transport in Porous Media

Treating the porous solid as a stationary, infinitely heavy extra species in the Maxwell–Stefan equations combines molecular diffusion, Knudsen diffusion and viscous flow in one linear system; in isobaric conditions it forces Graham's law $\sum_iN_i\sqrt{M_i}=0$.

Let a gas mixture of $n\ge2$ species with mole fractions $x_i>0$, $\sum_ix_i=1$, molar masses $M_i>0$, total pressure $p>0$ and viscosity $\mu>0$ flow isothermally at temperature $T$ through a porous medium with permeability $B_0>0$. Let $D^e_{ij}=D^e_{ji}>0$ be effective binary molecular diffusivities and $D^e_{iK}=K_0\sqrt{8RT/(\pi M_i)}$ effective Knudsen diffusivities with a common geometric constant $K_0>0$. The dusty-gas model postulates that the molar fluxes $N_i$ satisfy, for each $i$,

$$
\sum_{j\ne i}\frac{x_iN_j-x_jN_i}{D^e_{ij}}-\frac{N_i}{D^e_{iK}}=\frac{p\nabla x_i+x_i\nabla p}{RT}+\frac{x_iB_0\,p\,\nabla p}{\mu D^e_{iK}RT}.
$$

Claims. (i) For any given gradients the system has a unique solution $N=(N_1,\dots,N_n)$: its coefficient matrix $H$, defined by $-(HN)_i$ equal to the left side, is a nonsingular M-matrix. (ii) Graham's law: if $\nabla p=0$, then

$$
\sum_{i=1}^n\sqrt{M_i}\,N_i=0 .
$$

(iii) Limits: as all $D^e_{ij}\to\infty$ with $\nabla p=0$ (Knudsen regime) the solution tends to $N_i=-D^e_{iK}\,p\nabla x_i/(RT)$; as all $D^e_{iK}\to\infty$ with $\nabla p=0$ (molecular regime) it reduces to the Maxwell–Stefan relations $\sum_{j\ne i}(x_iN_j-x_jN_i)/D^e_{ij}=p\nabla x_i/(RT)$ for the fluxes, whose solution is then determined up to a common multiple of $x$ and requires one additional constraint such as Graham's law inherited from the finite-$D^e_{iK}$ problem.

## Context

The dusty-gas model is the workhorse description of gas transport in porous catalysts, membranes, fuel-cell electrodes and soils, interpolating between pore-size regimes without ad hoc switching.

## Depends on

- [Maxwell–Stefan Reciprocity and Positivity of the Fick Diffusion Matrix](maxwell-stefan-fick-matrix-spectrum.md)

## Proof depends on

- [Maxwell–Stefan Reciprocity and Positivity of the Fick Diffusion Matrix](maxwell-stefan-fick-matrix-spectrum.md)

## Expansion

Write $H=K+A$ with $K=\mathrm{diag}(1/D^e_{iK})$, $A_{ij}=-x_i/D^e_{ij}$ for $i\ne j$ and $A_{ii}=\sum_{k\ne i}x_k/D^e_{ik}$; the off-diagonal entries are negative and every column of $A$ sums to zero, so $H$ is strictly column diagonally dominant with positive diagonal and hence a nonsingular M-matrix. Summing the equations over $i$ with $\nabla p=0$, the molecular terms cancel by the antisymmetry of $x_iN_j-x_jN_i$ and the symmetry of $D^e_{ij}$, and $\sum_i\nabla x_i=0$, so $\sum_iN_i/D^e_{iK}=0$, which is Graham's law because $1/D^e_{iK}$ is proportional to $\sqrt{M_i}$. The limits follow from continuity of $H^{-1}$ away from singular limits and from the Maxwell–Stefan kernel analysis of the parent page. Prerequisites are the theory of M-matrices and diagonal dominance, the kinetic-theory justification of the dust-component construction, and the kernel description of the Maxwell–Stefan operator.

## Sources

- [E. A. Mason, A. P. Malinauskas, R. B. Evans, Flow and diffusion of gases in porous media, J. Chem. Phys. 46 (1967) 3199–3216](https://doi.org/10.1063/1.1841191)
