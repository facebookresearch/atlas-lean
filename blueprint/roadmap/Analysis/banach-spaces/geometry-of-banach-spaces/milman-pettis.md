# Milman–Pettis theorem

Let $E$ be a uniformly convex Banach space over $\mathbb{K} = \mathbb{R}$
or $\mathbb{C}$, and let $E^*$ be the space of continuous linear functionals on $E$. Then every
continuous linear functional $\Phi$ on $E^*$ is evaluation at a point: there is $x \in E$ with
$\Phi(f) = f(x)$ for every $f \in E^*$.

## Proof sketch

Normalize a nonzero $\Phi\in E^{**}$ to have norm one. By [Goldstine's theorem](../duality-and-weak-topologies/goldstine.md), a net $(x_i)$ in the closed unit ball of $E$
converges weak-star to $\Phi$ under the evaluation map. For each $\varepsilon>0$,
choose a uniform-convexity bound $\delta>0$ so that two unit-ball points
at distance greater than $\varepsilon$ have midpoint norm at most $1-\delta$.
Choose $f\in E^*$ of norm one with $\operatorname{Re}\Phi(f)>1-\delta$,
using a sign or a complex phase. Eventually $\operatorname{Re}f(x_i)>1-\delta$,
so the midpoint of any two such $x_i$ has norm greater than $1-\delta$.
Consequently $(x_i)$ is norm Cauchy. Completeness gives its norm limit in $E$,
and evaluating against each $f\in E^*$ identifies its image with $\Phi$.
Scaling then treats every nonzero $\Phi$, and zero is the evaluation at zero.

## Sources

- Haim Brézis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2011, [online edition](https://www.math.utoronto.ca/almut/Brezis.pdf),
  Theorem 3.31, pp. 77–78, in the real case. Taking real parts after the phase choice
  gives the same argument over the complex field.

- D. Milman, On some criteria for the regularity of spaces of the type (B), C. R. (Doklady) Acad. Sci. URSS 20 (1938), and B. Pettis, Duke Math. J. 1939, Milman-Pettis theorem that uniformly convex Banach spaces are reflexive; Clarkson uniform convexity 1936. The statement here is the case of a uniformly convex Banach space over $\mathbb{R}$ or $\mathbb{C}$, as the surjectivity of the canonical map into the bidual.
