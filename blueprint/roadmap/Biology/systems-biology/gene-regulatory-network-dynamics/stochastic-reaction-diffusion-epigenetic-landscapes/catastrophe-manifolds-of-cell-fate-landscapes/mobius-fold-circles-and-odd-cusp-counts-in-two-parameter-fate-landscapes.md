# Möbius fold circles and odd cusp counts in two-parameter fate landscapes

**Setting.** Let $X_\theta$ be a smooth family of vector fields on $\mathbb{R}^n$ (a gene-regulatory model) depending on a parameter $\theta\in\mathbb{R}^2$ (e.g. two morphogen levels), generic in the sense of singularity theory. As in the source (SI Sec. 2), every fold is between an attractor and an index-$1$ saddle: at each fold point, all eigenvalues of the Jacobian of $X_\theta$ other than the zero eigenvalue have negative real part. The *catastrophe manifold*

$$\mathcal{M}=\{(x,\theta): X_\theta(x)=0\}\subset\mathbb{R}^n\times\mathbb{R}^2$$

is generically a smooth surface, and $\chi:\mathcal{M}\to\mathbb{R}^2$, $(x,\theta)\mapsto\theta$, has as its only local singularities folds (locally $(x_1,x_2)\mapsto(x_1^2,x_2)$) and cusps (normal form $\dot x=\pm x^3+\theta_1x+\theta_2$). Fold points form smooth curves in $\mathcal{M}$; a closed one is a *fold circle* $C$, and its image $\chi(C)$ is the bifurcation set $B_C$.

**Bundles.** A rest point $x$ that is an attractor or an index-$1$ saddle is *pseudo-hyperbolic* if there are $a > b > 0$ such that exactly one eigenvalue of the Jacobian of $X_\theta$ at $x$ has real part $\ge -b$ and all others have real part $\le -a$; it then has a one-dimensional centre manifold whose tangent line varies smoothly with parameters. Index-$1$ saddles are always pseudo-hyperbolic, and attractors near a fold bifurcation are. A closed curve in $\mathcal M$ is *pseudo-hyperbolic* if each of its points is an index-$1$ saddle or a pseudo-hyperbolic attractor. At a fold point the one-dimensional centre manifold carries a definite flow direction, giving an orientation of its tangent line $\ell(\mathbf{x})$; along a closed curve $\Gamma\subset\mathcal{M}$ consisting of index-$1$ saddles or pseudo-hyperbolic attractors, the centre tangent lines form a line bundle $E^c_\Gamma\to\Gamma$, which is either a cylinder or a Möbius band. For a fold circle this is the *fold circle bundle* $\mathcal{C}_C$, and $C$ is called a *Möbius fold circle* if $\mathcal{C}_C$ is a Möbius band.

**Statements (generic families; as in the source, assume each connected component of $\mathcal M$ is diffeomorphic to a disk, so every simple closed curve in $\mathcal M$ has a well-defined interior and exterior).**

1. On a fold curve whose endpoints are not cusps, the number of cusps equals the number of switches of the fold orientation.
2. $\mathcal{C}_C$ is a Möbius band if and only if $C$ contains an odd number of cusps.
3. For a fold circle $C$, the following are equivalent: (i) $C$ is Möbius; (ii) $C$ contains an odd number of cusps; (iii) there is a simple closed pseudo-hyperbolic curve $\Gamma\subset\mathcal{M}$ enclosing $C$ (and no other fold circle exterior to $C$) such that $\chi|_\Gamma$ double covers a curve in parameter space and $E^c_\Gamma$ is Möbius. Each of these implies (iv): $C$ lies in an open disk of $\mathcal{M}$ on which $\chi$ has degree $2$. In particular, no Möbius fold circle lies inside another fold circle.
4. A simple closed pseudo-hyperbolic curve $\Gamma$ with $E^c_\Gamma$ Möbius contains an odd number of Möbius fold circles in its interior.

## Expansion

At a fold point the centre-manifold dynamics is $\dot x=\pm x^2+\dots$, so the flow direction orients $\ell(\mathbf{x})$ consistently along a cusp-free arc, and the normal form of the cusp shows the orientation reverses exactly at each cusp, giving statement 1. Going once around a fold circle, the fibres glue back with the original orientation precisely when the number of reversals is even, which is statement 2. The equivalences in statement 3 follow by deforming a small curve of saddles and attractors around $C$: its centre bundle is isotopic to the fold circle bundle, and over the exterior near $C$ each parameter value has two preimages, the saddle and the attractor that collide on $C$. For three-attractor regions, the elliptic-umbilic boundary behaviour forces the saddle bundle along the boundary to be Möbius, and statement 4 then produces the Möbius fold circle.

The source applies statement 4 to three-attractor decisions: when three fold bifurcation curves, one for each of three attractors, bound a region in the configuration of the elliptic umbilic, that region contains the bifurcation set of a Möbius fold circle and hence an odd number of cusps. The configuration is described there through figures and normal forms rather than as a hypothesis, so that application is not part of this statement.

## Sources

- David A. Rand, Archishman Raju, Meritxell Saez, Francis Corson and Eric D. Siggia, "Geometry of gene regulatory dynamics", Proceedings of the National Academy of Sciences 118 (2021), e2109729118, <https://doi.org/10.1073/pnas.2109729118>; numbering as in arXiv:2105.13722: supplementary sections "Catastrophe Manifold", "Counting cusps on fold curves & circles" (fold orientation, fold circle bundle and the characterization theorem of Möbius fold circles) and "Topological charge and the elliptic umbilic".
