# Largest-root bound for finite free convolution

This page concerns the largest root of the finite free additive convolution of two real-rooted polynomials. It compares that root, after the operator $\mathcal{U}_\alpha$ is applied, with the same quantity for each factor, as a finite analogue of Voiculescu's subordination bound.

Let $d \ge 1$ and let $p$ and $q$ be real-rooted polynomials of degree $d$ (all roots real) with positive leading coefficient, written $p(x) = \sum_{i=0}^{d} x^{d-i}(-1)^i a_i$ and $q(x) = \sum_{i=0}^{d} x^{d-i}(-1)^i b_i$. Their finite free (symmetric additive) convolution is

$$
p \boxplus_d q\,(x) = \sum_{k=0}^{d} x^{d-k}(-1)^k \sum_{i+j=k} \frac{(d-i)!\,(d-j)!}{d!\,(d-k)!}\, a_i b_j .
$$

For a real-rooted polynomial $r$, $\mathrm{maxroot}\, r$ is its largest root. For $\alpha > 0$, $\mathcal{U}_\alpha p = p - \alpha p'$, where $p'$ is the derivative of $p$.

**Theorem.** For every $\alpha > 0$,

$$
\mathrm{maxroot}\, \mathcal{U}_\alpha(p \boxplus_d q) \le \mathrm{maxroot}\, \mathcal{U}_\alpha p + \mathrm{maxroot}\, \mathcal{U}_\alpha q - \alpha d .
$$

## Proof sketch

The root bound uses the barrier function method. Track the inverse of the Cauchy transform $G_p(x) = p'(x)/p(x)$, and show that inverse Cauchy transforms are subadditive up to the stated correction.

## Depends on

- [Finite free additive convolution of polynomials](finite-free-additive-convolution.md)

## Proof depends on

- [Mixed characteristic polynomial](../../../Analysis/operator-algebras/kadison-singer-problem/mixed-characteristic-polynomial.md)
- [Finite free convolution preserves real roots](finite-free-convolution-preserves-real-roots.md)

## Sources

- Adam W. Marcus, Daniel A. Spielman, Nikhil Srivastava, "Finite free convolutions of polynomials", Probability Theory and Related Fields 182 (2022); arXiv:1504.00350. Theorem thm:sqsumTrans in Section sec:sqConvBound (Symmetric additive convolution).
