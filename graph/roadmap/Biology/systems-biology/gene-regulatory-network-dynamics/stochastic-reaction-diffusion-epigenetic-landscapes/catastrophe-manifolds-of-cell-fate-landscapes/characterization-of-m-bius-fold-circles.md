# Characterization of Möbius fold circles

This page is about closed fold curves in the catastrophe manifold of a two-parameter gene-regulatory model. It asks when the line bundle of centre directions along such a circle is a Möbius band, and how this relates to its cusps and to curves of saddles and attractors around it.

**Setting.** Let $X_\theta$ be a smooth family of vector fields on $\mathbb{R}^n$ (a gene-regulatory model) depending on a parameter $\theta\in\mathbb{R}^2$ (e.g. two morphogen levels). The *catastrophe manifold* is

$$\mathcal{M}=\{(x,\theta): X_\theta(x)=0\}\subset\mathbb{R}^n\times\mathbb{R}^2,$$

and $\chi:\mathcal{M}\to\mathbb{R}^2$ is the projection $(x,\theta)\mapsto\theta$. The family is assumed generic, and here this means all of the following. $\mathcal{M}$ is a smooth surface. The only local singularities of $\chi$ are folds (locally $(x_1,x_2)\mapsto(x_1^2,x_2)$) and cusps (normal form $\dot x=\pm x^3+\theta_1x+\theta_2$). The fold and cusp points form smooth curves in $\mathcal{M}$, on which the cusp points are isolated. Every fold is between an attractor and an index-$1$ saddle: at each fold point, all eigenvalues of the Jacobian of $X_\theta$ other than the zero eigenvalue have negative real part. Each connected component of $\mathcal{M}$ is diffeomorphic to a disk, so every simple closed curve in $\mathcal{M}$ has a well-defined interior (the open disk in its component that the curve bounds) and exterior (the rest of that component off the curve). A closed curve of fold points is a *fold circle* $C$, and its image $B_C=\chi(C)$ is its bifurcation set. A curve $\Gamma$ *encloses* $C$ if $C$ lies in the interior of $\Gamma$.

**Fold orientation.** At a fold point $\mathbf{x}=(x,\theta)$ the rest point $x$ has a one-dimensional centre manifold, with tangent line $\ell(\mathbf{x})$. The flow on this centre manifold carries a definite direction, and this direction gives an orientation of $\ell(\mathbf{x})$, the *fold orientation*.

**Bundles.** A rest point $x$ that is an attractor or an index-$1$ saddle is *pseudo-hyperbolic* if there are $a > b > 0$ such that exactly one eigenvalue of the Jacobian of $X_\theta$ at $x$ has real part $\ge -b$ and all others have real part $\le -a$; it then has a one-dimensional centre manifold whose tangent line varies smoothly with parameters. Index-$1$ saddles are always pseudo-hyperbolic, and attractors near a fold bifurcation are. A closed curve in $\mathcal M$ is *pseudo-hyperbolic* if each of its points is an index-$1$ saddle or a pseudo-hyperbolic attractor. Along such a closed curve $\Gamma\subset\mathcal{M}$ the centre tangent lines form a line bundle $E^c_\Gamma\to\Gamma$, which is either a cylinder or a Möbius band; $E^c_\Gamma$ is called Möbius when it is a Möbius band. Along a fold circle $C$ the lines $\ell(\mathbf{x})$ form the *fold circle bundle* $\mathcal{C}_C$, and $C$ is called a *Möbius fold circle* (or $C$ *is Möbius*) if $\mathcal{C}_C$ is a Möbius band.

**Double covers and degree.** $\chi|_\Gamma$ *double covers* a curve $\gamma$ in parameter space if $\chi$ maps $\Gamma$ onto the closed curve $\gamma$ as a two-to-one covering map. $\chi$ *has degree $2$* on an open disk $\mathcal{G}\subset\mathcal{M}$ if, at each regular value of $\chi|_{\mathcal{G}}$ in its image, the number of preimages in $\mathcal{G}$ where $\chi$ preserves orientation minus the number where it reverses orientation is $2$.

**Theorem.** Let the family be generic. For a fold circle $C$, the following are equivalent: (i) $C$ is Möbius; (ii) $C$ contains an odd number of cusps; (iii) there is a simple closed pseudo-hyperbolic curve $\Gamma\subset\mathcal{M}$ enclosing $C$ (and no other fold circle exterior to $C$) such that $\chi|_\Gamma$ double covers a curve in parameter space and $E^c_\Gamma$ is Möbius. Each of these implies (iv): $C$ lies in an open disk of $\mathcal{M}$ on which $\chi$ has degree $2$.

## Remarks

The source's claims beyond the statement above. In particular, no Möbius fold circle lies inside another fold circle (Rand, Raju, Saez, Corson and Siggia 2021, supplementary Sec. 4D "Conditions for a fold circle to be Möbius").

## Sources

- David A. Rand, Archishman Raju, Meritxell Saez, Francis Corson and Eric D. Siggia, "Geometry of gene regulatory dynamics", Proceedings of the National Academy of Sciences 118 (2021), e2109729118, <https://doi.org/10.1073/pnas.2109729118>; numbering as in arXiv:2105.13722: supplementary section "Catastrophe Manifold", Sec. 4A "The fold orientation", Theorem 1, Sec. 4D "Conditions for a fold circle to be Möbius".
