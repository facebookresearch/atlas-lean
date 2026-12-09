# Weighted balanced polyhedral complex

A pure `$d$`-dimensional rational polyhedral complex `$\Sigma$` in `$\mathbb{R}^n$` with positive integer weights `$m(\sigma)$` on `$d$`-cells is balanced if at every nonempty `$(d-1)$`-face `$\tau$` the weighted sum of primitive outgoing normal vectors vanishes modulo `$\operatorname{direction}(\operatorname{aff}(\tau))$`.

Let `$N \cong \mathbb{Z}^n$` be a free abelian group of rank `$n$` and `$N_{\mathbb{R}} = N \otimes_{\mathbb{Z}} \mathbb{R} \cong \mathbb{R}^n$`. Fix coordinates identifying `$N$` with `$\mathbb{Z}^n$` and `$N_{\mathbb{R}}$` with `$\mathbb{R}^n$`. A **weighted rational polyhedral complex** `$(\Sigma, m)$` of pure dimension `$d \ge 1$` is a finite rational polyhedral complex `$\Sigma$` in `$N_{\mathbb{R}}$` every maximal nonempty face `$\sigma$` of which has dimension `$d$`, equipped with a weight function `$m : \Sigma_d \to \mathbb{Z}_{>0}$` on its nonempty `$d$`-dimensional faces. Here cells are intersections of finitely many affine half-spaces with integer normals and real constants; represented empty cells and cells of other dimensions carry weight zero.

For each nonempty `$(d-1)$`-dimensional face (ridge) `$\tau \in \Sigma_{d-1}$`, let `$N_\tau = (\operatorname{aff}(\tau) - w_0) \cap N$` (for any `$w_0 \in \tau$`) be the saturated sublattice parallel to `$\tau$`, and for each maximal face `$\sigma \supset \tau$`, let `$u_{\sigma / \tau} \in N_\sigma / N_\tau \cong \mathbb{Z}$` be the unique primitive lattice generator pointing from `$\tau$` into `$\sigma$` (represented by `$v_\sigma \in N_\sigma$`). Choose primitive outgoing representatives for every nonempty codimension-one face incidence; their classes are nonzero and generate the image of the larger cell’s lattice in the common quotient, and their outgoing direction is expressed by the tangent inequalities at relative-interior points of the smaller face. The complex `$(\Sigma, m)$` satisfies the **balancing condition** (or **zero-tension condition**) at `$\tau$` if

$$\sum_{\substack{\sigma \in \Sigma_d \\ \sigma \supset \tau}} m(\sigma)\, v_\sigma \;\in\; N_\tau \qquad \text{in } N,$$

equivalently `$\sum_{\sigma \supset \tau} m(\sigma)\, u_{\sigma/\tau} = 0$` in `$N / N_\tau$`. The complex `$(\Sigma, m)$` is **balanced** if this holds at every nonempty `$(d-1)$`-dimensional face `$\tau \in \Sigma_{d-1}$`.

## Sources

- Diane Maclagan and Bernd Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in Mathematics 161, American Mathematical Society, 2015 ([doi:10.1090/gsm/161](https://doi.org/10.1090/gsm/161)), Section 3.3, Definition 3.3.1, pp. 110–113.
- Walter Gubler, *A Guide to Tropicalizations*, in *Algebraic and Combinatorial Aspects of Tropical Geometry*, Contemporary Mathematics 589, American Mathematical Society, 2013, pp. 125–189 ([doi:10.1090/conm/589/11745](https://doi.org/10.1090/conm/589/11745)), Section 13, Definition 13.1, pp. 176–177.
