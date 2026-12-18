# Debreu's generic finiteness theorem for regular economies

Let $f_1, \dots, f_m$ ($m \ge 1$ consumers, $\ell \ge 2$ commodities) be smooth demand functions as in [smooth regular exchange economy](smooth-regular-exchange-economy.md), and let $C \subseteq \Omega = (\mathbb{R}^\ell_{++})^m$ be the set of critical endowment profiles. Then:

1. $C$ is closed in $\Omega$ and has Lebesgue measure zero in $\mathbb{R}^{\ell m}$;
2. for every $\omega \in \Omega \setminus C$ the set $E(\omega)$ of equilibrium prices is finite;
3. every $\omega_0 \in \Omega \setminus C$ has an open neighborhood $U \subseteq \Omega \setminus C$ and $C^1$ maps $g_1, \dots, g_k \colon U \to S$ with pairwise disjoint values such that $E(\omega) = \{g_1(\omega), \dots, g_k(\omega)\}$ for every $\omega \in U$.

## Remarks

Almost every smooth exchange economy is regular, and a regular economy has only finitely many equilibria, each depending continuously on the endowments. This justifies local comparative statics in general equilibrium theory.

## Expansion

1. *Numeraire coordinates.* Identify $S$ with $\mathbb{R}^{\ell - 1}_{++}$ through $p \mapsto (p^1 / p^\ell, \dots, p^{\ell-1} / p^\ell)$ and let $\hat{Z}(\hat{p}, \omega)$ be the first $\ell - 1$ coordinates of $Z_\omega(\hat{p}, 1)$. By Walras's law, the equilibrium set is $\hat{Z}^{-1}(0)$.
2. *Submersion.* Changing $\omega_1$ by a vector $\Delta$ with $p \cdot \Delta = 0$ leaves consumer $1$'s income unchanged and changes $Z_\omega(p)$ by $-\Delta$. Such $\Delta$ realize every vector of $\mathbb{R}^{\ell - 1}$ in the first $\ell - 1$ coordinates, so $0$ is a regular value of $\hat{Z}$ and the equilibrium set $\mathcal{E}$ is a $C^1$ submanifold of dimension $\ell m$.
3. *Critical economies are critical values.* At $(p, \omega) \in \mathcal{E}$ the projection $\pi|_{\mathcal{E}}$ has invertible derivative exactly when $J_\omega(p)$ is nonsingular, so $C$ is the set of critical values of $\pi|_{\mathcal{E}}$, a $C^1$ map between manifolds of equal dimension $\ell m$. In countably many local $C^1$ charts of $\mathcal{E}$ it is a $C^1$ map between open subsets of $\mathbb{R}^{\ell m}$; in equal dimension a derivative fails to be surjective exactly when its determinant is zero, so [Images of critical sets, equal or higher dimension](../../../../MeasureTheory/geometric-measure-theory/null-images-of-differentiable-maps/add-haar-image-eq-zero-of-has-fderiv-wit.md) gives $C$ Lebesgue measure zero.
4. *Properness.* If $\omega_n \to \omega \in \Omega$ and $p_n \in E(\omega_n)$, then every income $p_n \cdot \omega_{n,i}$ stays bounded away from $0$ and the aggregate endowment $\sum_i \omega_{n,i}$, which equals aggregate demand at $p_n$, stays bounded, so the boundary condition keeps $p_n$ in a compact subset of $S$. Hence $\pi|_{\mathcal{E}}$ is proper, which makes $C$ closed and every fiber over a regular value compact and discrete, hence finite.
5. *Local structure.* Over a regular value, the inverse function theorem and properness show that $\pi|_{\mathcal{E}}$ is a finite covering on a neighborhood, whose local inverses give the maps $g_j$.

## Depends on

- [Smooth regular exchange economy](smooth-regular-exchange-economy.md)

## Proof depends on

- [Images of critical sets, equal or higher dimension](../../../../MeasureTheory/geometric-measure-theory/null-images-of-differentiable-maps/add-haar-image-eq-zero-of-has-fderiv-wit.md)
- [Inverse function theorem](../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- Gerard Debreu, "Economies with a Finite Set of Equilibria", *Econometrica* 38(3):387–392, 1970, [doi:10.2307/1909545](https://doi.org/10.2307/1909545).
