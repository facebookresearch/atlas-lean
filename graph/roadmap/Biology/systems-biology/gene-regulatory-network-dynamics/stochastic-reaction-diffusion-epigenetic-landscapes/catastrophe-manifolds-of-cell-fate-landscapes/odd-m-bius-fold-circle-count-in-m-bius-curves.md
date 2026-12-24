# Odd Möbius fold circle count in Möbius curves

This page is about closed curves of saddles and attractors in the catastrophe manifold of a two-parameter gene-regulatory model. It asks what a twisted bundle of centre directions along such a curve forces about the fold circles inside the curve.

**Setting.** Let $X_\theta$ be a smooth family of vector fields on $\mathbb{R}^n$ (a gene-regulatory model) depending on a parameter $\theta\in\mathbb{R}^2$ (e.g. two morphogen levels). The *catastrophe manifold* is

$$\mathcal{M}=\{(x,\theta): X_\theta(x)=0\}\subset\mathbb{R}^n\times\mathbb{R}^2,$$

and $\chi:\mathcal{M}\to\mathbb{R}^2$ is the projection $(x,\theta)\mapsto\theta$. The family is assumed generic, and here this means all of the following. $\mathcal{M}$ is a smooth surface. The only local singularities of $\chi$ are folds (locally $(x_1,x_2)\mapsto(x_1^2,x_2)$) and cusps (normal form $\dot x=\pm x^3+\theta_1x+\theta_2$). Fold points form smooth curves in $\mathcal{M}$. Every fold is between an attractor and an index-$1$ saddle: at each fold point, all eigenvalues of the Jacobian of $X_\theta$ other than the zero eigenvalue have negative real part. Each connected component of $\mathcal{M}$ is diffeomorphic to a disk, so every simple closed curve in $\mathcal{M}$ has a well-defined interior (the part of its component that is a disk bounded by the curve) and exterior. A closed curve of fold points is a *fold circle* $C$.

**Bundles.** A rest point $x$ that is an attractor or an index-$1$ saddle is *pseudo-hyperbolic* if there are $a > b > 0$ such that exactly one eigenvalue of the Jacobian of $X_\theta$ at $x$ has real part $\ge -b$ and all others have real part $\le -a$; it then has a one-dimensional centre manifold whose tangent line varies smoothly with parameters. Index-$1$ saddles are always pseudo-hyperbolic, and attractors near a fold bifurcation are. A closed curve in $\mathcal M$ is *pseudo-hyperbolic* if each of its points is an index-$1$ saddle or a pseudo-hyperbolic attractor. Along such a closed curve $\Gamma\subset\mathcal{M}$ the centre tangent lines form a line bundle $E^c_\Gamma\to\Gamma$, which is either a cylinder or a Möbius band; $E^c_\Gamma$ is called Möbius when it is a Möbius band. At a fold point $\mathbf{x}$ the rest point also has a one-dimensional centre manifold, with tangent line $\ell(\mathbf{x})$; along a fold circle $C$ these lines form the *fold circle bundle* $\mathcal{C}_C$, and $C$ is called a *Möbius fold circle* if $\mathcal{C}_C$ is a Möbius band.

**Theorem.** (Generic families.) A simple closed pseudo-hyperbolic curve $\Gamma$ with $E^c_\Gamma$ Möbius contains an odd number of Möbius fold circles in its interior.

## Remarks

The source's claims beyond the statement above. For three-attractor regions, the elliptic-umbilic boundary behaviour forces the saddle bundle along the boundary to be Möbius, and this theorem then produces the Möbius fold circle (Rand, Raju, Saez, Corson and Siggia 2021, supplementary section "Topological charge and the elliptic umbilic"). The source applies this theorem to three-attractor decisions: when three fold bifurcation curves, one for each of three attractors, bound a region in the configuration of the elliptic umbilic, that region contains the bifurcation set of a Möbius fold circle and hence an odd number of cusps (Rand, Raju, Saez, Corson and Siggia 2021, supplementary section "Topological charge and the elliptic umbilic"). The configuration is described there through figures and normal forms rather than as a hypothesis.

## Sources

- David A. Rand, Archishman Raju, Meritxell Saez, Francis Corson and Eric D. Siggia, "Geometry of gene regulatory dynamics", Proceedings of the National Academy of Sciences 118 (2021), e2109729118, <https://doi.org/10.1073/pnas.2109729118>; numbering as in arXiv:2105.13722: supplementary section "Catastrophe Manifold", Sec. 4 "Counting cusps on fold curves & circles", Sec. 4D, Proposition 5, and the section "Topological charge and the elliptic umbilic".
