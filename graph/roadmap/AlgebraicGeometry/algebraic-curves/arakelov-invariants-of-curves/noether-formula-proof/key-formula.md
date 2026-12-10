# The key formula and the norm of its trivialization

For an integer $g \ge 1$, let $\mathcal{A}_g$ be the stack over $\operatorname{Spec} \mathbb{Z}$
of pairs $(f \colon A \to S, \Theta)$ with $A$ an abelian scheme of relative dimension $g$ over a
scheme $S$ and $\Theta \subset A$ an effective symmetric relative divisor defining a principal
polarization. Let $f \colon \mathfrak{X}_g \to \mathcal{A}_g$ be the universal abelian scheme, with
unit section $e$ and divisor $\Theta_g$, and put

$$\omega_g = e^* \Omega^g_{\mathfrak{X}_g / \mathcal{A}_g} = f_* \Omega^g_{\mathfrak{X}_g /
\mathcal{A}_g}, \qquad TH_g = e^* \mathcal{O}_{\mathfrak{X}_g}(\Theta_g), \qquad \xi_g =
TH_g^{\otimes -2} \otimes \omega_g.$$

1. There is an integer $N \ge 1$ such that $\xi_g^{\otimes N}$ is trivial on $\mathcal{A}_g$; a
   trivialization of $\xi_g^{\otimes N}$ is unique up to sign on each irreducible component of
   $\mathcal{A}_g$. One can take $N = 4$.
2. For $(A, \Theta)$ in $\mathcal{A}_g(\mathbb{C})$, give $H^0(A, \Omega^g_{A/\mathbb{C}})$ the
   hermitian product $(\alpha \mid \beta) = (i/2)^g (-1)^{g(g-1)/2} \int_{A(\mathbb{C})} \alpha
   \wedge \overline{\beta}$, and $\mathcal{O}_A(\Theta)$ the unique smooth hermitian metric whose
   curvature form is invariant under translations and for which the canonical section $s$ satisfies
   $\int_{A(\mathbb{C})} \lVert s \rVert^2 \, dh = 2^{-g/2}$, with $dh$ the Haar measure of total
   mass $1$. With the induced metrics on $\omega_g$, $TH_g$ and $\xi_g$, a trivialization of
   $\xi_g^{\otimes N}$ has norm $(2\pi)^{Ng}$ on $\mathcal{A}_g(\mathbb{C})$.

## Depends on

None among the pages.

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the torsion of $\xi_g$ in the Picard group of $\mathcal{A}_g$ and the triviality of
  $\xi_g^{\otimes 4}$ (Moret-Bailly 1990, Théorème 0.2, p. 204);
- the two irreducible components of $\mathcal{A}_g$ and $H^0(\mathcal{A}_g^{\pm}, \mathbb{G}_m) =
  \{-1, +1\}$, which give the uniqueness up to sign (Moret-Bailly 1989, p. 492);
- the identification of the trivialization with the fourth power of the theta-null section on the
  Siegel upper half-space (Moret-Bailly 1990, Théorème 0.5, p. 206) and the computation of its norm
  (Moret-Bailly 1990, Théorème 3.3, p. 216).

## Sources

- L. Moret-Bailly, *La formule de Noether pour les surfaces arithmétiques*, Invent. Math. 98 (1989), 491–498, <https://doi.org/10.1007/BF01393833>, §1.0, Théorème 1.1, §1.2 and Théorème 1.3, pp. 491–492.
- L. Moret-Bailly, *Sur l'équation fonctionnelle de la fonction thêta de Riemann*, Compos. Math. 75 (1990), 203–217, <https://www.numdam.org/item?id=CM_1990__75_2_203_0>, Théorème 0.2, p. 204, and Théorème 3.3, p. 216 ("La section $\varphi_g$ de
  $\Delta_g^{\otimes 4}$ est de norme $(2\pi)^{4g}$", with $\Delta_g$ the bundle written $\xi_g$
  in the 1989 paper). The 1989 paper cites this result from the preprint version.
