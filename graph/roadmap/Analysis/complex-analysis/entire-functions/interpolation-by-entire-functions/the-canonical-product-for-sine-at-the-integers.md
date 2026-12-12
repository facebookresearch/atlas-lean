# The canonical product for sine at the integers

For $N\geq 0$ put

$$P_N(z)=\pi z\prod_{n=1}^N\left(1-\frac{z^2}{n^2}\right),\qquad z\in\mathbb C.$$

On every compact subset of the plane, $P_N$ converges uniformly to $\sin(\pi z)$. The product is absolutely convergent there: the deviations of its paired factors from $1$, namely $-z^2/n^2$, have summable supremum norms on each compact set. This includes compact sets containing integers. At $0$ the prefactor vanishes; at a nonzero integer $k$ the product vanishes once $N\geq |k|$.

## Depends on

- [Power series of the exponential function](../../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md): the complex sine is $\sin w=(e^{iw}-e^{-iw})/(2i)$.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): compactness is taken in the complex plane.
- [Normal convergence of a series of functions on a set](../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/converges-normally-on.md): absolute convergence on a compact set here is measured on the factors minus one, not the factors themselves.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md): for $|w|<1/2$, integrate the derivative $-1/(1-w)$ of $\operatorname{Log}(1-w)$ along the segment from $0$ to $w$. This gives $|\operatorname{Log}(1-w)|\le 2|w|$.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): on $|z|\le R$ the deviations are bounded by $R^2/n^2$, a summable sequence. On a sufficiently far tail $|z^2/n^2|<1/2$, so the series of principal logarithms converges uniformly. Its exponential gives a nonzero tail. The finite initial factors account for all zeros.
- [Locally uniform limits of holomorphic functions are holomorphic](../../cauchy-theory/locally-uniform-limit-of-holomorphic.md): write $P$ for the entire limit. Multiplying the two factors $(1-z/n)e^{z/n}$ and $(1+z/n)e^{-z/n}$ leaves $1-z^2/n^2$. The product of these paired factors equals $1$ at $0$, hence $P'(0)=\pi$.
- [Weierstrass convergence theorem for derivatives](../../several-complex-variables/locally-uniform-limits-of-holomorphic-functions/tendsto-locally-uniformly-on-fderiv.md): off the integers, differentiate the finite products and pass to the limit. Their logarithmic derivatives give $P'(z)/P(z)=1/z+\sum_{n\ge1}2z/(z^2-n^2)$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): differentiating the two exponentials defining the sine gives the cosine. Thus the logarithmic derivative of $\sin(\pi\xi)$ is $\pi\cot(\pi\xi)$, with residue one at each of its simple integer zeros.
- [Residue theorem for a simple closed curve](../../cauchy-theory/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md): fix $z\notin\mathbb Z$. On the positively oriented rectangle with sides $\operatorname{Re}\xi=\pm(N+1/2)$ and $\operatorname{Im}\xi=\pm N$, integrate $\pi\cot(\pi\xi)/(\xi^2-z^2)$. For large $N$ the residues at $\pm z$ sum to $\pi\cot(\pi z)/z$ (zero residues are allowed); at each integer $|k|\le N$ the residue is $1/(k^2-z^2)$.
- [ML estimate for contour integrals](../../cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md): on the vertical sides $|\cot(\pi\xi)|\le1$ and on the horizontal sides it is at most $(e^{2\pi N}+1)/(e^{2\pi N}-1)$, by the exponential formula for cotangent. The rectangle has perimeter $8N+2$, while $|\xi^2-z^2|\ge N^2-|z|^2$ there. Thus the integral tends to zero. Pairing the integer residues gives exactly $P'(z)/P(z)=\pi\cot(\pi z)$.
- [A function with zero derivative on a region is constant](../../cauchy-theory/cauchy-riemann-equations/zero-derivative-on-region-is-constant.md): the quotient $\sin(\pi z)/P(z)$ has zero derivative off the integers and is therefore constant on that connected open set. Its limit at zero is $1$ by the derivatives at zero. Continuity gives the identity at the integers as well.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=204), v1.10 (November 5, 2026), §8.2.2, Proposition 8.2.6, pp. 203–204. The proof pairs opposite zeros and compares logarithmic derivatives. The rectangular contour calculation for the cotangent expansion is posed as an exercise in Exercise 8.2.6(a–c), p. 204.
- Pinned Mathlib: [the pointwise limit of the prefactored finite products](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/EulerSineProd.lean#L274-L277), [uniform convergence of the unprefactored products on compact sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Cotangent.lean#L109-L127) and [the normalized limit away from zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Cotangent.lean#L129-L140). The normalized quotient is not used at zero.
