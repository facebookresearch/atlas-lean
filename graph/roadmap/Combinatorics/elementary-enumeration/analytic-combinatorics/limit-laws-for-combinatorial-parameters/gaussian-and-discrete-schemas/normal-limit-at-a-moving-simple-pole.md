# Normal convergence from a moving simple pole

Take a power series $F(z,u)=\sum_{n,k\ge0} f_{n,k}z^nu^k$ analytic at $(0,0)$, with $f_{n,k}\ge0$. At $u=1$ require a single pole in $|z|\le R$, simple and at a point $0<\rho<R$. Near $u=1$ suppose $F=N/D$, where $N,D$ extend holomorphically across the closed $z$-disk, $N(\rho,1)\ne0$, and $D(\cdot,1)$ has no other zero there. Require $D_z(\rho,1)D_u(\rho,1)\ne0$. For the root branch $\rho(u)$ with $\rho(1)=\rho$, let $B(u)=\rho/\rho(u)$ and require $v(B)>0$.

For all sufficiently large $n$, assume that $f_n(u)=\sum_{k\ge0} f_{n,k} u^k$ converges on a common neighbourhood of $1$ and equals the $z^n$ Taylor coefficient of $N/D$ there. The row sum $f_n(1)$ is eventually positive. The law with PGF $f_n(u)/f_n(1)$ then has mean $n m(B)+O(1)$ and variance $n v(B)+O(1)$. Its CDF after exact standardisation is $\Phi(x)+O(n^{-1/2})$, uniformly for real $x$.

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)

## Proof depends on

- [Quasi-power approximation at a moving simple pole](quasi-power-approximation-at-a-moving-simple-pole.md)
- [Uniform coefficient extraction at a moving simple pole](uniform-coefficient-extraction-at-a-moving-simple-pole.md)
- [Mean and variance under a quasi-power approximation](quasi-power-moments.md)
- [Quantitative normal convergence for quasi-powers](quasi-power-normal-limit.md)

## Proof outline

The quasi-power approximation at the moving pole puts the probability generating function $f_n(u)/f_n(1)$ in the form $A(u)B(u)^n(1+O(\kappa_n^{-1}))$ of the Quasi-powers Theorem, with $\beta_n=n$, and the variability condition is $v(B)>0$. The uniform estimate $f_n(u)=c(u)\rho(u)^{-n}+O(r^{-n})$ at the moving pole, with $\sup_u|\rho(u)|<r$, makes the relative error geometric in $n$, so $\kappa_n^{-1}=O(n^{-1/2})$. The Quasi-powers Theorem then gives the mean, the variance and the normal approximation with speed $O(n^{-1/2})$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.6, Theorem IX.9, conditions (i)–(iii), Eq. (37) and proof through Eq. (41), pp. 656–657; §IX.5, Theorem IX.8, Eqs. (28)–(30), pp. 645–646](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [errata](https://ac.cs.princeton.edu/errata), entries for p. 656: the disk $|z|\le R$, and the variance, not the standard deviation, in the last sentence of Theorem IX.9.
- Flajolet and Sedgewick, [Proposition III.1, Eqs. (8)–(9), p. 157; §IX.1, the horizontal coefficient series and its normalisation, p. 617](https://ac.cs.princeton.edu/home/AC.pdf).
