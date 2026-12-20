# Factorization of an entire function by its zeros and an exponential

Let $f$ be an entire function that is not identically zero. Let $m$ be its order at the origin, with $m=0$ if $f(0)\ne0$, and list its nonzero zeros as $a_j$, with each zero repeated according to its multiplicity. There are nonnegative integers $\ell_j$ and an entire function $g$ such that, with $E_\ell$ the elementary factor of index $\ell$ (recalled on the right),

$$f(z)=z^m e^{g(z)}\prod_j E_{\ell_j}(z/a_j),\qquad E_\ell(w)=(1-w)\exp\!\left(\sum_{k=1}^{\ell}\frac{w^k}{k}\right).$$

The empty sum gives $E_0(w)=1-w$. For an infinite list, the product converges uniformly absolutely on compact subsets of the plane: on each compact set the partial products of $1+|E_{\ell_j}(z/a_j)-1|$ converge uniformly to finite values.

## Depends on

- [Entire functions](../growth-of-entire-functions-along-continua/entire.md): both the given function and the exponent are holomorphic on the whole plane.
- [Multiplicity of a root of $f = w$](../value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): take the target value to be zero; the order at $0$ is accounted for separately by $z^m$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the elementary factor uses the complex exponential of a polynomial.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): convergence is required on each compact subset, not uniformly on the whole plane.
- [Elementary factors for products with prescribed zeros](../../weierstrass-products-on-open-sets/elementary-factor.md): the factors $E_{\ell_j}$ of the product are these elementary factors.
- [Compact-uniform absolute convergence of a product of holomorphic functions](../../weierstrass-products-on-open-sets/holomorphic-product-and-zeros.md): gives the meaning of uniform absolute convergence on compact subsets used for an infinite list.

## Proof depends on

- [Factorization at a zero of a holomorphic function](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/factorization-at-a-holomorphic-zero.md): at each listed zero the numerator and the canonical product including the origin factor have equal vanishing orders $k$. Factor both as $(z-a)^k$ times a holomorphic function that does not vanish at $a$; cancelling $(z-a)^k$ leaves a quotient of these two factors, which is holomorphic near $a$ with nonzero value there.
- [Primitive of a function on a plane region](../../cauchy-theory/contour-integrals-and-antiderivatives/primitive-on-a-plane-region.md): the entire function $h^{\prime}/h$ below has a primitive on the whole plane.
- [A function with zero derivative on a region is constant](../../cauchy-theory/cauchy-riemann-equations/zero-derivative-on-region-is-constant.md): for the resulting zero-free entire quotient $h$, take an entire primitive $G$ of $h^{\prime}/h$. Then $he^{-G}$ has zero derivative and is a nonzero constant. Adding a logarithm of that constant to $G$ gives an entire logarithm of $h$.

## Expansion

Attach the canonical-product construction in Theorem 8.2.4 (p. 201): for the repeated list of nonzero zeros it supplies elementary-factor indices giving uniform absolute convergence on compact sets and exactly the prescribed orders. Attach also the holomorphic logarithm of a zero-free entire function (Corollary 4.3.4, p. 100), which needs three facts: the derivative of a holomorphic function is holomorphic, so $h^{\prime}/h$ is entire; every entire function has an entire primitive; and every nonzero complex number $c$ satisfies $e^{\operatorname{Log} c}=c$.

## Related topics

- [Weierstrass theorem on prescribed simple zeros](../weierstrass-factorization.md): prescribing simple zeros constructs some entire function; the factorization here recovers the given function and retains repeated zeros.
- [Entire functions with prescribed zero multiplicities](prescribed-zero-multiplicities.md): the existence form of Theorem 8.2.4, on which the proof rests; it gives no product form, so the construction stays under Expansion.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=202), v1.10 (November 5, 2026), §8.2.1, Corollary 8.2.5 and its proof, printed p. 202. See [Definition 8.2.1, p. 200, and Theorem 8.2.4, p. 201](https://www.jirka.org/ca/ca.pdf#page=200), for the elementary factors and construction, and [Corollary 4.3.4, p. 100](https://www.jirka.org/ca/ca.pdf#page=100), for the holomorphic logarithm.
- Pinned Mathlib gives the [local factorization by the order of an analytic function](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Order.lean#L90-L95), an [entire primitive](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/HasPrimitives.lean#L310-L313), and [a logarithm of a nonzero complex constant](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L41-L44).
