# Hankel-contour approximation for coefficients of semi-large powers

Let $H(z)=\sum_{j\ge0}h_jz^j$ have finite positive radius of convergence $\rho$ and holomorphic continuation to a Delta domain at $\rho$. In that domain, write $Z=1-z/\rho$ and use the principal power $Z^\lambda$. Assume

$$
H(z)=\sigma-cZ^\lambda+O(Z),\qquad 0<\lambda<1,\quad \sigma>0,\quad c>0.
$$

Let $\mathcal H$ be the path that comes from $-\infty-i$ along the line $\operatorname{Im}t=-1$ to $-i$, follows the right half of the unit circle from $-i$ through $1$ to $i$, and returns along the line $\operatorname{Im}t=1$ towards $-\infty+i$; on it use the principal power $t^\lambda$. For positive integers $n,k$, put $x_{n,k}=k/n^\lambda$. For each compact interval $K\subset(0,\infty)$, the $o(1)$ below tends to zero uniformly over $k$ with $x_{n,k}\in K$ as $n\to\infty$:

$$
[z^n]H(z)^k=\frac{\sigma^k\rho^{-n}}{n}\left(\frac{1}{2\pi i}\int_{\mathcal H}\exp\!\left(t-\frac{c}{\sigma}x_{n,k}t^\lambda\right)dt+o(1)\right).
$$

The integral is improper along the two horizontal rays.

## Depends on

- [Delta domains](../../singularity-analysis/transfer-theorems/transfer-in-delta-domains/delta-domain.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [Cauchy's theorem for a curve minus small circles](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/curve-integral-eq-sum-circle-integral.md)
- [Change of variables in a complex line integral](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/curve-integral-map-eq-comp-mul-deriv.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Proof outline

The coefficient integral is taken over a classical Hankel contour around $\rho$, and the change of variable $z=\rho(1-t/n)$ rescales it.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.11.2, Theorem IX.16(i), printed p. 709, and the proof of case (i), the displayed approximation before Eq. (106), printed p. 710](https://ac.cs.princeton.edu/home/AC.pdf).
