# Chayes-Chayes-Lieb Existence Theorem for Classical Density Functional Theory

For a classical grand canonical system in a bounded region, every admissible one-body density is produced by exactly one one-body potential, the intrinsic free energy is a convex Legendre transform, and the equilibrium density uniquely minimizes the grand potential functional.

Let $\Lambda\subset\mathbb{R}^d$ be bounded and measurable with positive volume, $\beta>0$, and let $\phi:\mathbb{R}^d\to\mathbb{R}$ be an even, measurable, bounded, stable pair potential. For a measurable one-body potential $u:\Lambda\to[-\infty,\infty)$ with $\int_\Lambda e^{\beta u}<\infty$ (here $u=\mu-V$ combines the chemical potential $\mu$ and the external potential $V$), define the grand partition function and grand potential

$$
\Xi[u]=\sum_{N\ge0}\frac{1}{N!}\int_{\Lambda^N}\exp\Bigl(\beta\sum_{i}u(x_i)-\beta\sum_{i<j}\phi(x_i-x_j)\Bigr)dX,\qquad \Omega[u]=-\beta^{-1}\ln\Xi[u],
$$

and let $\rho_u$ be the one-body density of the corresponding grand canonical state. Let $\mathcal D$ be the set of measurable $\rho:\Lambda\to(0,\infty)$ with $\int_\Lambda\rho<\infty$ and $\int_\Lambda\rho|\ln\rho|<\infty$.

**Theorem.** (i) For every $\rho\in\mathcal D$ there is a $u$ with $\rho_u=\rho$ almost everywhere, and $u$ is unique up to null sets; equivalently, $V$ is unique up to an additive constant absorbed into $\mu$.

(ii) The functional $\mathcal F[\rho]=\sup_u\bigl(\Omega[u]+\int_\Lambda u\rho\bigr)$ is convex, finite on $\mathcal D$, and satisfies $\Omega[u]=\inf_\rho\bigl(\mathcal F[\rho]-\int_\Lambda u\rho\bigr)$.

(iii) For each admissible $u$ the infimum in (ii) is attained exactly at $\rho=\rho_u$, so the equilibrium density is the unique minimizer of $\mathcal F[\rho]+\int_\Lambda(V-\mu)\rho$.

## Context

This theorem places classical density functional theory, the main computational tool for inhomogeneous fluids, interfaces, confinement and solvation, on a rigorous footing. It is the classical analogue of the Hohenberg-Kohn and Mermin theorems.

## Depends on

None.

## Proof depends on

None.

## Expansion

Uniqueness follows from the Gibbs variational principle: the grand potential equals the minimum over probability measures of energy minus entropy, the relative entropy is strictly convex, and two potentials with the same density would give contradictory strict inequalities. Existence is proved by maximizing the strictly concave functional $u\mapsto\Omega[u]+\int u\rho$, showing the maximizing sequence is tight using stability and boundedness of $\phi$ and the entropy bound $\int\rho|\ln\rho|<\infty$, and identifying the Euler-Lagrange equation with $\rho_u=\rho$. Convexity and the Legendre duality then follow from Fenchel-Moreau. Prerequisites include the Gibbs variational principle for grand canonical point processes, lower semicontinuity of relative entropy, and Fenchel-Moreau duality on weighted $L^1$ spaces.

## Sources

- [J. T. Chayes, L. Chayes and E. H. Lieb, The inverse problem in classical statistical mechanics, Commun. Math. Phys. 93 (1984) 57-121](https://doi.org/10.1007/BF01218639)
- [R. Evans, The nature of the liquid-vapour interface and other topics in the statistical mechanics of non-uniform, classical fluids, Adv. Phys. 28 (1979) 143-200](https://doi.org/10.1080/00018737900101365)
