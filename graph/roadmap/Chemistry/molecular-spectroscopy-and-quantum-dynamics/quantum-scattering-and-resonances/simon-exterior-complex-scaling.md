# Simon Exterior Complex Scaling Theorem

For fixed-nuclei molecular electronic Hamiltonians, which are not dilation analytic, complex scaling applied only outside a ball containing the nuclei yields operators whose real eigenvalues and non-real discrete eigenvalues do not depend on the scaling angle, defining molecular resonance curves $E(\mathbf{R})-i\Gamma(\mathbf{R})/2$.

Let $\mathbf{R}=(R_1,\dots,R_K)$ be fixed nuclear positions in $\mathbb{R}^3$ with charges $Z_A>0$, and let

$$
H(\mathbf{R})=\sum_{i=1}^n\left(-\frac12\Delta_i-\sum_{A=1}^K\frac{Z_A}{|x_i-R_A|}\right)+\sum_{i<j}\frac{1}{|x_i-x_j|}
$$

be the clamped-nuclei electronic Hamiltonian on $L^2(\mathbb{R}^{3n})$ in atomic units. Fix $r_0>\max_A|R_A|$. For real $\theta$ let $U_\theta$ be the unitary exterior dilation induced, in each electron coordinate, by the radial map $x\mapsto x$ for $|x|\le r_0$ and $x\mapsto(r_0+e^{\theta}(|x|-r_0))\,x/|x|$ for $|x|>r_0$, and let $H_\theta(\mathbf{R})=U_\theta H(\mathbf{R})U_\theta^{-1}$. Then:

1. The family $\theta\mapsto H_\theta(\mathbf{R})$ extends to an analytic family of closed operators for $0\le\operatorname{Im}\theta<\pi/2$, defined by complex continuation of the coordinate map in the exterior region with matching conditions at $|x_i|=r_0$.

2. For $0<\operatorname{Im}\theta<\pi/2$, the essential spectrum of $H_\theta(\mathbf{R})$ is the union of the half-lines $\tau+e^{-2i\operatorname{Im}\theta}[0,\infty)$ over the thresholds $\tau$ given by the discrete eigenvalues of the exterior-scaled Hamiltonians of the ions with fewer electrons, and $0$.

3. The discrete eigenvalues of $H_\theta(\mathbf{R})$ do not depend on $\operatorname{Im}\theta$ once uncovered by the rotated essential spectrum; the real ones away from thresholds are the eigenvalues of $H(\mathbf{R})$, and the non-real ones lie in the lower half plane, do not depend on the choice of $r_0>\max_A|R_A|$, and are the poles of the meromorphic continuation of $\langle f,(H(\mathbf{R})-z)^{-1}g\rangle$ for a dense set of vectors $f,g$ analytic for the exterior dilation.

4. These non-real eigenvalues, written $E(\mathbf{R})-i\Gamma(\mathbf{R})/2$ with $\Gamma(\mathbf{R})>0$, define the molecular resonance curves.

## Context

Exterior complex scaling makes complex-scaling resonance theory available within the Born-Oppenheimer picture, giving rigorous meaning to autoionizing and electron-molecule shape-resonance potential curves used in dissociative attachment and recombination.

## Depends on

- [Aguilar-Balslev-Combes Complex-Scaling Theorem](aguilar-balslev-combes-complex-scaling.md)

## Proof depends on

- [Aguilar-Balslev-Combes Complex-Scaling Theorem](aguilar-balslev-combes-complex-scaling.md)

## Expansion

The Coulomb singularities at the nuclei lie inside the ball $|x|\le r_0$, where the coordinates are left real, so the potentials are analytic in $\theta$ in the exterior region and the scaled kinetic energy with its interface conditions defines a closed operator. The Aguilar-Balslev-Combes arguments then go through: an HVZ-type analysis with exterior scaling locates the essential spectrum, unitarity of $U_\theta$ for real $\theta$ together with analyticity gives $\operatorname{Re}\theta$-independence of eigenvalues, and continuation of resolvent matrix elements for exterior-analytic vectors identifies the non-real eigenvalues with resonance poles, independent of $r_0$ because the density classes for two radii share a common dense subset. Prerequisites are the construction of exterior-scaled operators with interface conditions, the HVZ theorem in this setting, and a density theorem for exterior-dilation-analytic vectors.

## Sources

- B. Simon, The definition of molecular resonance curves by the method of exterior complex scaling, Phys. Lett. A 71, 211-214 (1979): [doi:10.1016/0375-9601(79)90165-8](https://doi.org/10.1016/0375-9601%2879%2990165-8)
