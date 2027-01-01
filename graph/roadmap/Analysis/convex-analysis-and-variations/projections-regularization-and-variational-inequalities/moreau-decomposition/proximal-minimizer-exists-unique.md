# Existence and uniqueness of the proximal minimizer

Let $H$ be a real [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) and let $f$ belong to [$\Gamma_0(H)$](gamma-zero.md). For every $z\in H$, the function $\Phi_z : H\to(-\infty,+\infty]$ defined by

$$
\Phi_z(u)=\tfrac12\|u-z\|^2+f(u)
$$

has a unique minimizer $x\in H$, that is, $\Phi_z(x)\le\Phi_z(u)$ for every $u\in H$.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [The classes $\Gamma(H)$ and $\Gamma_0(H)$](gamma-zero.md)

## Proof depends on

- [The classes $\Gamma(H)$ and $\Gamma_0(H)$](gamma-zero.md)

## Expansion

- Prove that every $f\in\Gamma_0(H)$ has a continuous affine minorant (Moreau, §2.b, p. 276).
- Prove that closed balls in $H$ are weakly compact (used without proof in Moreau, §3.a, p. 278).

## Sources

- J.-J. Moreau, "Proximité et dualité dans un espace hilbertien", *Bulletin de la Société Mathématique de France* 93 (1965), 273–299, <http://www.numdam.org/item/BSMF_1965__93__273_0/>, §3.a, Proposition and proof, p. 278; §2.b, p. 276 (affine minorants).
