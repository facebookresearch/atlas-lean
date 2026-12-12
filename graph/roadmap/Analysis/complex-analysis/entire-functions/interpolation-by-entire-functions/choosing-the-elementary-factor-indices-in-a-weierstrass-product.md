# Choosing the elementary-factor indices in a Weierstrass product

Let $c_k$ be distinct points of $\mathbb C$ with no finite accumulation point, and prescribe a positive integer order $m_k$ at each. List the nonzero points as $a_1,a_2,\ldots$, repeating each $c_k\ne0$ exactly $m_k$ times. Let $m$ be the prescribed order at zero, or $0$ if zero is not listed. For $\ell\ge0$ set

$$E_\ell(w)=(1-w)\exp\!\left(\sum_{j=1}^{\ell}\frac{w^j}{j}\right),$$

where the sum is empty for $\ell=0$. Choose nonnegative integers $\ell_n$ such that, for every $r>0$,

$$\sum_n\left(\frac r{|a_n|}\right)^{\ell_n+1}<\infty.$$

Then $F(z)=z^m\prod_n E_{\ell_n}(z/a_n)$ is entire and its zeros are exactly the $c_k$, of orders $m_k$. The product over the nonzero points converges uniformly absolutely on each compact set: the partial products of $1+|E_{\ell_n}(z/a_n)-1|$ converge uniformly there to finite values. The choice $\ell_n=n-1$ always satisfies the displayed condition. For a finite list the sum and product are finite.

## Depends on

- [Entire functions](../growth-of-entire-functions-along-continua/entire.md): the resulting function is holomorphic throughout the complex plane.
- [Multiplicity of a root of $f = w$](../value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): multiplicity is prescribed by repetitions of a point, not by the index of an elementary factor.
- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the correction in each factor uses the complex exponential.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): uniform absolute convergence is required on each compact set separately.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): enclose a given compact set in a closed disc about zero; the closed disc is itself compact.
- [Every infinite subset of a compact space has a limit point](../../../../Topology/compactness/compact-implies-limit-point-compact.md): every fixed disc contains only finitely many distinct prescribed points, each with finite multiplicity, so the infinite repeated list escapes to infinity.
- [Tail of a geometric series](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): for fixed $r$, eventually $|a_n|\ge2r$. With $\ell_n=n-1$ the tail of the displayed sum is bounded by $\sum 2^{-n}$.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): for any admissible indices, the elementary-factor estimate bounds $|E_{\ell_n}(z/a_n)-1|$ by $(r/|a_n|)^{\ell_n+1}$ on $|z|\le r$ once $|a_n|\ge r$. The majorant does not depend on $z$.
- [Locally uniform limits of holomorphic functions are holomorphic](../../cauchy-theory/locally-uniform-limit-of-holomorphic.md): the compact-uniform product limit is holomorphic. At a listed nonzero point, remove its finitely many simple-zero factors; the remaining product still converges uniformly absolutely on compact sets and is nonzero at that particular point, so the removed factors give its exact order. At the origin every elementary factor has value one.

## Expansion

Attach the simple zero at $w=1$ and the bound $|1-E_\ell(w)|\le |w|^{\ell+1}$ for $|w|\le1$ (Definition 8.2.1, the following paragraph, and Lemma 8.2.3, p. 200), and the passage from uniformly summable absolute deviations on a compact disc to uniform absolute product convergence and convergence of the original products (Propositions 8.1.7–8.1.8, p. 198), with the pointwise zero-factor test (Proposition 8.1.4, p. 197), as combined in Corollary 8.1.9, p. 199.

## Related topics

- [Weierstrass theorem on prescribed simple zeros](../weierstrass-factorization.md): the existence of an entire function with prescribed simple zeros does not specify which products realize arbitrary multiplicities.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=201), v1.10 (November 5, 2026), §8.2.1, Theorem 8.2.4, condition (8.1) and proof, printed p. 201. [Definition 8.2.1 and Lemma 8.2.3, p. 200](https://www.jirka.org/ca/ca.pdf#page=200), give the elementary factors and deviation bound; the paragraph at the foot of p. 200 specifies the finite-list convention. The product and zero test is [Corollary 8.1.9, p. 199](https://www.jirka.org/ca/ca.pdf#page=199).
