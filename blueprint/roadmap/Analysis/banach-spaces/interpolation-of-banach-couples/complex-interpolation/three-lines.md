# Hadamard three-lines inequality in a normed complex space

Let $E$ be a normed complex vector space, not necessarily complete, and let
$f:\mathbb C\to E$ be bounded and continuous on $0\le\operatorname{Re}z\le1$ and
complex differentiable on $0<\operatorname{Re}z<1$.
Let $a,b\in\mathbb R$ satisfy $\|f(it)\|\le a$ and $\|f(1+it)\|\le b$ for every real $t$.
These bounds imply $a,b\ge0$. Then, for every $z$ in the closed strip,

$$\|f(z)\|\le a^{1-\operatorname{Re}z}b^{\operatorname{Re}z}.$$

Use nonnegative real powers, including $0^0=1$.

## Idea

Holomorphy interpolates boundary norm bounds multiplicatively across a strip. Applying the
scalar maximum principle to continuous linear functionals yields the vector-valued inequality.

## Sources

- Jöran Bergh and Jörgen Löfström, *Interpolation Spaces: An Introduction*, Springer-Verlag,
  1976, [Some Classical Theorems](https://link.springer.com/chapter/10.1007/978-3-642-66451-9_1),
  for the scalar
  three-lines inequality.
- The mathlib Community, [*mathlib4*](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Hadamard.lean),
  for the normed-complex-space form, including boundary points and incomplete targets.
- [Edition and statement-source evidence](../../../../../sources/classical-functional-analysis-source-evidence.md).
