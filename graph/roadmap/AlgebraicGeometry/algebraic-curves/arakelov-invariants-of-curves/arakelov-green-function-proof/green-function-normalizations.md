# Two normalizations of the Arakelov–Green function

Let $X$ be a compact connected Riemann surface of positive genus with Arakelov $(1,1)$-form
$\mu$, let $G$ be the function of [Arakelov's theorem](normalized-arakelov-green-function.md), and let
$\mathrm{gr}_\mu \colon (X \times X) \setminus \Delta \to \mathbb{R}$ be the Green function for
$\mu$ in Bruin's sense: smooth, with a logarithmic singularity along the diagonal, and such that
for fixed $w$, in the sense of distributions, $\frac{1}{2\pi} \, d * d \, \mathrm{gr}_\mu(z, w) =
\delta_w(z) - \mu(z)$ and $\int_{z \in X \setminus \{w\}} \mathrm{gr}_\mu(z, w) \, \mu(z) = 0$, with
$*dx = dy$ and $*dy = -dx$. Then

$$\mathrm{gr}_\mu(P, Q) = \log G(P, Q) \quad \text{for } P \ne Q.$$

## Depends on

- [Arakelov's theorem on the Green function](normalized-arakelov-green-function.md)
- [The conformal Laplacian on functions and currents](conformal-laplacian-on-currents.md)

## Proof depends on

- [Arakelov's theorem on the Green function](normalized-arakelov-green-function.md), for uniqueness
  applied to the transposed kernel $(P,Q)\mapsto\exp(\mathrm{gr}_\mu(Q,P))$, extended by zero on the diagonal
- [Symmetry of the Arakelov–Green function](symmetry-of-the-arakelov-green-function.md), to exchange
  the arguments of $G$ after applying uniqueness

## Sources

- R. de Jong, *Arakelov invariants of Riemann surfaces*, Doc. Math. 10 (2005), 311–329, <https://doi.org/10.4171/dm/190>, Theorem 1.1, p. 312 (the function $G$).
- P. Bruin, *Appendix: Merkl's method of bounding Green functions*, in A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, pp. 126–137, <https://doi.org/10.2140/ant.2014.8.89>, p. 126 (the Green function $\mathrm{gr}_\mu$).
- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, §2.1, p. 94, which writes the Arakelov–Green function as $\mathrm{gr}_X$ with
  references including de Jong's paper, and the Arakelov metrics through $\log \lVert 1 \rVert(Q) =
  \mathrm{gr}_X(D, Q)$, where de Jong puts $\lVert s \rVert(Q) = G(P, Q)$.
