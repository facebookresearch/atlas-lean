# Factorization of an entire function by its zeros and an exponential

Let $f$ be an entire function that is not identically zero. Let $m$ be its order at the origin, with $m=0$ if $f(0)\ne0$, and list its nonzero zeros as $a_j$, with each zero repeated according to its multiplicity. There are nonnegative integers $\ell_j$ and an entire function $g$ such that

$$f(z)=z^m e^{g(z)}\prod_j E_{\ell_j}(z/a_j),\qquad E_\ell(w)=(1-w)\exp\!\left(\sum_{k=1}^{\ell}\frac{w^k}{k}\right).$$

The empty sum gives $E_0(w)=1-w$. For an infinite list, the product converges uniformly absolutely on compact subsets of the plane: on each compact set the partial products of $1+|E_{\ell_j}(z/a_j)-1|$ converge uniformly to finite values.

## Depends on

- [Entire functions](../growth-of-entire-functions-along-continua/entire.md): both the given function and the exponent are holomorphic on the whole plane.
- [Multiplicity of a root of $f = w$](../tur-n-s-three-value-problem/root-mult.md): take the target value to be zero; the order at $0$ is accounted for separately by $z^m$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): the elementary factor uses the complex exponential of a polynomial.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): convergence is required on each compact subset, not uniformly on the whole plane.

## Proof depends on

- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../cauchy-theory/isolated-singularities/riemann-removable-singularity.md): at each listed zero the numerator and the canonical product including the origin factor have equal vanishing orders. Cancelling the common power leaves a quotient of holomorphic functions with nonzero values there, so the quotient extends with nonzero value.
- [A function with zero derivative on a region is constant](../../cauchy-theory/cauchy-riemann-equations/zero-derivative-on-region-is-constant.md): for the resulting zero-free entire quotient $h$, take an entire primitive $G$ of $h^{\prime}/h$. Then $he^{-G}$ has zero derivative and is a nonzero constant. Adding a logarithm of that constant to $G$ gives an entire logarithm of $h$.

## Expansion

Attach the canonical-product construction in Theorem 8.2.4 (p. 201): for the repeated list of nonzero zeros it supplies elementary-factor indices giving uniform absolute convergence on compact sets and exactly the prescribed orders.

## Related topics

- [Weierstrass theorem on prescribed simple zeros](../weierstrass-factorization.md): prescribing simple zeros constructs some entire function; the factorization here recovers the given function and retains repeated zeros.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=202), v1.10 (November 5, 2026), §8.2.1, Corollary 8.2.5 and its proof, printed p. 202. See [Definition 8.2.1, p. 200, and Theorem 8.2.4, p. 201](https://www.jirka.org/ca/ca.pdf#page=200), for the elementary factors and construction, and [Corollary 4.3.4, p. 100](https://www.jirka.org/ca/ca.pdf#page=100), for the holomorphic logarithm.
- Pinned Mathlib gives the [local factorization by the order of an analytic function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Order.lean#L90-L95), an [entire primitive](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/HasPrimitives.lean#L310-L313), and [a logarithm of a nonzero complex constant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L41-L44).
