# Rohr–Saavedra–Bascompte structural stability of mutualistic networks

This node covers the structural-stability framework that R. P. Rohr, S. Saavedra, and J. Bascompte (2014) introduced for bipartite mutualistic ecological networks (such as plant–pollinator communities), and the linear-algebraic feasibility analysis behind it, for Lotka–Volterra dynamics $\dot{x} = \operatorname{diag}(x)(r - A x)$ with $S$ species. Here $A$ is an invertible interaction matrix combining intraguild competition and interguild mutualism. A community is *feasible* if the equilibrium $x^* = A^{-1} r$ satisfies $x^* > 0$ coordinatewise, which holds exactly when the intrinsic growth-rate vector $r$ lies in the *feasibility domain* $D_F(A) = \{A x : x \in (0, \infty)^S\}$, the open cone spanned by the columns of $A$. The structural stability of coexistence is measured by the normalized solid angle $\Omega(A)$ of this cone, the fraction of the unit sphere $S^{S-1}$ that lies in $D_F(A)$; it equals the Gaussian orthant integral $\Omega(A) = |\det A|\,\pi^{-S/2} \int_{x \ge 0} e^{-\lVert A x \rVert^2}\,dx$ (Saavedra et al., 2017). Rohr, Saavedra, and Bascompte applied this framework numerically to observed mutualistic networks, within a mean-field parameterization of competition, mutualistic strength and mutualistic trade-off, and found that the observed network architectures maximize the range of conditions compatible with the stable coexistence of all species. That finding is computational, not a theorem.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of the feasibility domain $D_F(A) = \{A x : x > 0\}$ of a generalized Lotka–Volterra interaction matrix $A$ and its normalized spherical volume $\Omega(A)$.
2. Exact representation of $\Omega(A)$ as a positive-orthant Gaussian integral (Ribando / Gourion–Seeger formula) and global stability conditions when $A$ is Volterra–Lyapunov dissipative.
3. The mean-field parameterization of bipartite mutualistic interaction matrices used by Rohr, Saavedra, and Bascompte, and the computation of $\Omega(A)$ and of the deviation between the structural vector and $r$ on which their numerical comparison of observed networks rests.

## Sources

- R. P. Rohr, S. Saavedra, and J. Bascompte, "On the structural stability of mutualistic systems", *Science* 345 (2014), 1253497.
- S. Saavedra, R. P. Rohr, J. Bascompte, O. Godoy, N. J. B. Kraft, and J. M. Levine, "A structural approach for understanding multispecies coexistence", *Ecological Monographs* 87 (2017), 470–486.
