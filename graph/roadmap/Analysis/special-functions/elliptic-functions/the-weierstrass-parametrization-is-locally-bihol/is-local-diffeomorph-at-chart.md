# The Weierstrass parametrization is locally biholomorphic in the charts of $E_L$

Let $L$
be a period pair with lattice $\Lambda$, Weierstrass function $\wp$ and derivative $\wp'$. For
every $z \in \mathbb{C}$ exactly one of the following holds, and in each case the indicated chart
coordinate of $E_L(\mathbb{C})$ composed with the parametrization is a local diffeomorphism of
class $C^\omega$ at $z$ for the model `𝓘(ℂ)`:
* $z \notin \Lambda$ and $\wp'(z) \ne 0$ (the image is an affine point with $y \ne 0$, where $x$
  is a chart): $\wp$ is a local biholomorphism at $z$;
* $z \notin \Lambda$ and $\wp'(z) = 0$ (the image is an affine point with $y = 0$, where $y$ is a
  chart): $\wp'$ is a local biholomorphism at $z$;
* $z \in \Lambda$ (the image is the point at infinity, where $x/y$ is a chart): $\wp/\wp'$ is a
  local biholomorphism at $z$.

This is the local content of Milne's Proposition 3.7 on $\mathbb{C}$ (before passing to the
quotient $\mathbb{C}/\Lambda$); the statement that the induced bijection
$\mathbb{C}/\Lambda \to E_L(\mathbb{C})$ is an isomorphism of Riemann surfaces is not stated,
since Mathlib has no complex-manifold structures on these spaces.

## Sources

- Milne, *Elliptic Curves*, 2nd ed., Chapter III, §3, Proposition 3.7 and its proof, p. 95.
