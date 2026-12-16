# Two-ray contour approximation for coefficients of centred semi-large powers

Let $H(z)=\sum_{j\ge0}h_jz^j$ have nonnegative real coefficients, support of largest span one, finite positive radius of convergence $\rho$, and holomorphic continuation to a Delta domain at $\rho$. In that domain, write $Z=1-z/\rho$ and use the principal power $Z^\lambda$. Assume

$$
H(z)=\sigma-aZ+cZ^\lambda+O(Z^2),\qquad 1<\lambda<2,\quad \sigma>0,\quad a>0,\quad c>0.
$$

Put $\mu=a/\sigma$. Let $\mathcal L$ be the path that comes from infinity along the ray $\{1+re^{-i\pi/\lambda}:r\ge0\}$ to $1$ and leaves along the ray $\{1+re^{i\pi/\lambda}:r\ge0\}$; on it use the principal power $t^\lambda$. For positive integers $n,k$, set $x_{n,k}=(k-n/\mu)/n^{1/\lambda}$. For each compact interval $K\subset\mathbb R$, the $o(1)$ below tends to zero uniformly over $k$ with $x_{n,k}\in K$ as $n\to\infty$:

$$
[z^n]H(z)^k=\frac{\sigma^k\rho^{-n}}{n^{1/\lambda}}\left(\frac{1}{2\pi i}\int_{\mathcal L}\exp\!\left(\frac{c}{a}t^\lambda-\mu x_{n,k}t\right)dt+o(1)\right).
$$

The integral is improper along the two rays.

## Depends on

- [Delta domains](../../singularity-analysis/transfer-theorems/delta-domain.md)
- [Span and period of a coefficient support](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/support-span.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/residues-and-the-argument-principle/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [Change of variables in a complex line integral](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/curve-integral-map-eq-comp-mul-deriv.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)
- [Equality in the radial bound for a nonnegative series](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/radial-equality-nonnegative-series.md)

## Proof outline

The coefficient integral is taken over a loop whose part near $\rho$ consists of two rays meeting on the real axis at distance $\rho n^{-1/\lambda}$ to the left of $\rho$, and the change of variable $z=\rho(1-t/n^{1/\lambda})$ rescales it.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.11.2, Theorem IX.16(ii), printed p. 709, and the proof of case (ii), the first displayed approximation, printed p. 710](https://ac.cs.princeton.edu/home/AC.pdf).
