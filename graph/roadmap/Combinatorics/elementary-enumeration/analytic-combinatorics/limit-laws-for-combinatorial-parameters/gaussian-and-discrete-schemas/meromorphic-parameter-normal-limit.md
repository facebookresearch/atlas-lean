# Normal convergence from a moving simple pole

Take a power series $F(z,u)=\sum_{n,k\ge0} f_{n,k}z^nu^k$ analytic at $(0,0)$, with $f_{n,k}\ge0$. At $u=1$ require a single pole in $|z|\le R$, simple and at a point $0<\rho<R$. Near $u=1$ suppose $F=N/D$, where $N,D$ extend holomorphically across the closed $z$-disk, $N(\rho,1)\ne0$, and $D(\cdot,1)$ has no other zero there. Require $D_z(\rho,1)D_u(\rho,1)\ne0$. For the root branch $\rho(u)$ with $\rho(1)=\rho$, let $B(u)=\rho/\rho(u)$ and require $v(B)>0$.

For all sufficiently large $n$, assume that $f_n(u)=\sum_{k\ge0} f_{n,k} u^k$ converges on a common neighbourhood of $1$ and equals the $z^n$ Taylor coefficient of $N/D$ there. The row sum $f_n(1)$ is eventually positive. The law with PGF $f_n(u)/f_n(1)$ then has mean $n m(B)+O(1)$ and variance $n v(B)+O(1)$. Its CDF after exact standardisation is $\Phi(x)+O(n^{-1/2})$, uniformly for real $x$.

## Expansion

Task: obtain the normalized quasi-power using the uniform pole estimate and the counting-row sums (Eq. (37) and the estimate after Eq. (41), pp. 656–657).

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)

## Proof depends on

- [Uniform coefficient extraction at a moving simple pole](uniform-coefficient-extraction-at-a-moving-simple-pole.md)
- [Quantitative normal convergence for quasi-powers](quasi-power-normal-limit.md)

## Sources

The linear term concerns the variance, as in Eq. (37) and the authors’ correction to p. 656, not the standard deviation.

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.6, Theorem IX.9, conditions (i)–(iii), Eq. (37) and proof through Eq. (41), pp. 656–657; §IX.5, Theorem IX.8, Eqs. (28)–(30), pp. 645–646](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [book errata](https://ac.cs.princeton.edu/errata), p. 656, disk and linear variance (not linear standard deviation).
- Flajolet and Sedgewick, [Proposition III.1, Eqs. (8)–(9), p. 157; §IX.1, horizontal coefficient series and its normalisation, p. 617](https://ac.cs.princeton.edu/home/AC.pdf).
