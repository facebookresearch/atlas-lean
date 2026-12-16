# Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc

Let $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ be the open unit disc, and let $f\colon \mathbb{D} \to \mathbb{C}$ be holomorphic with $f(\mathbb{D}) \subseteq \mathbb{D}$ and $f(0) = 0$. Then $|f(z)| \le |z|$ for every $z \in \mathbb{D}$.

## Proof sketch

Define $g(z) = f(z)/z$ for $z \ne 0$. Since $f(0) = 0$, $g(z) \to f'(0)$ as $z \to 0$, so $g$ is bounded near $0$, and by Riemann's theorem on removable singularities it extends to a holomorphic function on $\mathbb{D}$. For $0 < r < 1$ and $|z| = r$ we have $|g(z)| \le 1/r$, so the maximum modulus principle gives $|g(z)| \le 1/r$ for all $|z| \le r$. Fixing $z$ and letting $r \to 1$ yields $|g(z)| \le 1$, that is, $|f(z)| \le |z|$.

## Expansion

A good expansion of this node links each result it uses: Holomorphic function.

## Proof depends on

- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-and-three-circles-theorems/maximum-modulus-principle.md)
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../cauchy-theory/zeros-isolated-singularities-and-laurent-series/isolated-singularities/riemann-removable-singularity.md)

## Sources

- Elias M. Stein and Rami Shakarchi, Complex Analysis, Princeton Lectures in Analysis, vol. 2, Princeton University Press, 2003.
