# Normal convergence from a moving algebraic singularity

Let $F(z,u)=\sum_{n,k\ge0} f_{n,k}z^nu^k$ be analytic at $(0,0)$ and have $f_{n,k}\ge0$. Suppose $A,B,C$ are holomorphic on $|z|\le r$, $|u-1|<\epsilon$, for $r,\epsilon>0$. For some $0<r_0\le r$, let $F=A+BC^{-\alpha}$ for $|z|<r_0$ near $u=1$, using a single analytic branch and a fixed $\alpha\notin\mathbb Z_{\le0}$. At $u=1$ let $C$ have just one zero in $|z|\le r$, simple and at $0<\rho<r$. Require $B(\rho,1)\ne0$ and $C_z(\rho,1)C_u(\rho,1)\ne0$. Write $\rho(u)$ for the continuing zero and set $L(u)=\rho/\rho(u)$; assume $v(L)>0$.

Assume that for all sufficiently large $n$ the row $f_n(u)=\sum_{k\ge0} f_{n,k}u^k$ converges on a common neighbourhood of $1$ and agrees with the $z^n$ Taylor coefficient of the given representation. Then, for the law with PGF $f_n(u)/f_n(1)$, the mean is $n m(L)+O(1)$ and the variance is $n v(L)+O(1)$. Under exact standardisation the CDF is $\Phi(x)+O(n^{-1/2})$, uniformly for $x\in\mathbb R$.

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)

## Proof depends on

- [Uniform extraction at a moving algebraic singularity](moving-algebraic-singularity-coefficients.md)
- [Quantitative normal convergence for quasi-powers](quasi-power-normal-limit.md)
- [Mean and variance under a quasi-power approximation](quasi-power-moments.md)

## Proof outline

By (62) at $u=1$, $f_n(1)$ is asymptotic to a nonzero multiple of $\rho^{-n}n^{\alpha-1}$; since the coefficients are non-negative, $f_n(1)>0$ for large $n$. The uniform coefficient estimate makes the PGF $f_n(u)/f_n(1)$ satisfy the conditions of the quasi-powers theorem, which gives the normal limit with speed $O(n^{-1/2})$; the mean and variance follow the general formula for a moving singularity.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.7.2, Theorem IX.12(i)–(iii) and footnote 15, p. 676, and its proof, pp. 677–678, including Eq. (62), p. 677; §IX.6, Eq. (37), p. 656](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [book errata](https://ac.cs.princeton.edu/errata), entries for pp. 676 and 678 ("standard deviation" -> "variance").
- Flajolet and Sedgewick, [Proposition III.1, Eqs. (8)–(9), p. 157; §IX.1, horizontal coefficient series and its normalisation, p. 617](https://ac.cs.princeton.edu/home/AC.pdf).
