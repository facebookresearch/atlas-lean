# Cusps on a fold curve count orientation switches

This page is about the fold curves in the catastrophe manifold of a two-parameter gene-regulatory model. It asks how the cusp points on such a curve relate to the direction of the flow on the centre manifold at its fold points.

**Setting.** Let $X_\theta$ be a smooth family of vector fields on $\mathbb{R}^n$ (a gene-regulatory model) depending on a parameter $\theta\in\mathbb{R}^2$ (e.g. two morphogen levels). The *catastrophe manifold* is

$$\mathcal{M}=\{(x,\theta): X_\theta(x)=0\}\subset\mathbb{R}^n\times\mathbb{R}^2,$$

and $\chi:\mathcal{M}\to\mathbb{R}^2$ is the projection $(x,\theta)\mapsto\theta$. The family is assumed generic, and here this means all of the following. $\mathcal{M}$ is a smooth surface. The only local singularities of $\chi$ are folds (locally $(x_1,x_2)\mapsto(x_1^2,x_2)$) and cusps (normal form $\dot x=\pm x^3+\theta_1x+\theta_2$). The fold and cusp points form smooth curves in $\mathcal{M}$, called *fold curves*, on which the cusp points are isolated. Every fold is between an attractor and an index-$1$ saddle: at each fold point, all eigenvalues of the Jacobian of $X_\theta$ other than the zero eigenvalue have negative real part. A fold curve is either open, with its endpoints on the boundary of $\mathcal{M}$, or closed.

**Fold orientation.** At a fold point $\mathbf{x}=(x,\theta)$ the rest point $x$ has a one-dimensional centre manifold. Its tangent line $\ell(\mathbf{x})$ varies smoothly as $\mathbf{x}$ moves along the fold curve. The flow on this centre manifold carries a definite direction, and this direction gives an orientation of $\ell(\mathbf{x})$, the *fold orientation*. A *switch* of the fold orientation is a point of the fold curve where, as $\mathbf{x}$ moves along the curve, the fold orientation is reversed relative to the smoothly varying line $\ell(\mathbf{x})$.

**Lemma.** In a generic family: On a fold curve whose endpoints are not cusps, the number of cusps equals the number of switches of the fold orientation.

## Expansion

At a fold point the centre-manifold dynamics is $\dot x=\pm x^2+\dots$, so the flow direction orients $\ell(\mathbf{x})$ consistently along a cusp-free arc, and the normal form of the cusp shows the orientation reverses exactly at each cusp.

## Sources

- David A. Rand, Archishman Raju, Meritxell Saez, Francis Corson and Eric D. Siggia, "Geometry of gene regulatory dynamics", Proceedings of the National Academy of Sciences 118 (2021), e2109729118, <https://doi.org/10.1073/pnas.2109729118>; numbering as in arXiv:2105.13722: supplementary Sec. 4A "The fold orientation" (in Sec. 4 "Counting cusps on fold curves & circles").
