# Normal convergence from a moving algebraic singularity

Let $F(z,u)=\sum_{n,k\ge0} f_{n,k}z^nu^k$ be analytic at $(0,0)$ and have $f_{n,k}\ge0$. Suppose $A,B,C$ are holomorphic on $|z|\le r$, $|u-1|<\epsilon$, for $r,\epsilon>0$. For some $0<r_0\le r$, let $F=A+B C^{-a}$ for $|z|<r_0$ near $u=1$, using a single analytic branch and a fixed $a\notin\mathbb Z_{\le0}$. At $u=1$ let $C$ have just one zero in $|z|\le r$, simple and at $0<\rho<r$. Require $B(\rho,1)\ne0$ and $C_z(\rho,1)C_u(\rho,1)\ne0$. Write $\rho(u)$ for the continuing zero and set $L(u)=\rho/\rho(u)$; assume $v(L)>0$.

Assume that for all sufficiently large $n$ the row $f_n(u)=\sum_{k\ge0} f_{n,k}u^k$ converges on a common neighbourhood of $1$ and agrees with the $z^n$ Taylor coefficient of the given representation. Let $Q(z,u)=C(z,u)/(1-z/\rho(u))$ with the removable value at the root. Using the power branch of the germ, one has on a smaller fixed parameter disk, uniformly in $u$,

$$f_n(u)=\frac{B(\rho(u),u)Q(\rho(u),u)^{-a}}{\Gamma(a)}\,\rho(u)^{-n}n^{a-1}(1+O(n^{-1})).$$

The row sum $f_n(1)$ is eventually positive. For the law with PGF $f_n(u)/f_n(1)$, the mean is $n m(L)+O(1)$ and the variance is $n v(L)+O(1)$. Under exact standardisation the CDF is $\Phi(x)+O(n^{-1/2})$, uniformly for $x\in\mathbb R$.

## Expansion

Missing: the simple holomorphic root and uniform transfer of the model and remainder in a common scaled domain (Theorem IX.12, pp. 676–678).

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)

## Proof depends on

- [Uniform coefficient transfer for power remainders](uniform-power-remainder-transfer.md)
- [Quantitative normal convergence for quasi-powers](quasi-power-normal-limit.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)
- [Rouché's theorem on a disc](../../../../../Analysis/complex-analysis/cauchy-theory/residues-and-the-argument-principle/rouch-s-theorem/rouche-closed-ball.md)
- [Coefficient expansion of an algebraic power](../../singularity-analysis/transfer-theorems/algebraic-power-coefficients.md)
- [Delta domains](../../singularity-analysis/transfer-theorems/delta-domain.md)

## Sources

The variance, rather than the standard deviation, has the linear scale (authors’ corrections to pp. 676 and 678). The coefficient estimate uses (63)–(64); the remainder power in the prose immediately before (64) has its sign reversed relative to (63).

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.7.2, Theorem IX.12(i)–(iii), footnote 15 and Eqs. (60)–(64), pp. 676–678; Eq. (37), p. 656, and Theorem IX.8 as invoked on p. 678](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [book errata](https://ac.cs.princeton.edu/errata), pp. 676 and 678, linear variance (not linear standard deviation).
- Flajolet and Sedgewick, [Proposition III.1, Eqs. (8)–(9), p. 157; §IX.1, horizontal coefficient series and its normalisation, p. 617](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [Appendix B.5, Theorem B.4, p. 753](https://ac.cs.princeton.edu/home/AC.pdf); [Theorem VI.1, pp. 381–384](https://ac.cs.princeton.edu/home/AC.pdf).
- Pinned Mathlib implementation inputs: [OpenPartialHomeomorph.hasFPowerSeriesAt_symm for the triangular inverse](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Inverse.lean).
