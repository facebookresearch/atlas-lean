# Normal convergence from a varying singular exponent

Let $F(z,u)=\sum_{n,k\ge0}f_{n,k}z^nu^k$ be analytic at $(0,0)$ with $f_{n,k}\ge0$. For $r>\rho>0$ and $\epsilon>0$, suppose $A(z,u),B(z,u)$ are holomorphic on the closed polydisk $|z|\le r$, $|u-1|\le\epsilon$, $a(u)$ is holomorphic on the parameter disk, and $C(z)$ is holomorphic on the $z$-disk with just one zero, simple at $\rho$. In the coefficient germ let $F=A+B C^{-a(u)}$, using a branch continued on a common slit domain. Assume $B(\rho,1)\ne0$, $a(1)\in\mathbb R\setminus\{0,-1,-2,\ldots\}$ and $a'(1)+a''(1)>0$.

For all sufficiently large $n$, suppose the counting rows $f_n(u)=\sum_{k\ge0}f_{n,k}u^k$ converge on a common neighbourhood of $1$ and are the $z^n$ Taylor coefficients of this representation. Factor $C(z)=(1-z/\rho)Q(z)$ with $Q$ nonvanishing. On a smaller fixed disk about $u=1$ one has, uniformly in $u$ and with powers in the chosen branch,

$$f_n(u)=\frac{B(\rho,u)Q(\rho)^{-a(u)}}{\Gamma(a(u))}\,\rho^{-n}n^{a(u)-1}(1+O(n^{-1/2})).$$

The row sum $f_n(1)$ is eventually positive. The law with PGF $f_n(u)/f_n(1)$ has mean $a'(1)\log n+O(1)$ and variance $(a'(1)+a''(1))\log n+O(1)$. Its exactly standardised CDF is $\Phi(x)+O((\log n)^{-1/2})$ uniformly on $\mathbb R$.

## Expansion

Missing: the compact-uniform power-model coefficient estimate for the exponent range in the proof of Theorem IX.11 (pp. 669–670).

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Delta domains](../../singularity-analysis/transfer-theorems/delta-domain.md)

## Proof depends on

- [Uniform coefficient transfer for power remainders](uniform-power-remainder-transfer.md)
- [Quantitative normal convergence for quasi-powers](quasi-power-normal-limit.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-and-logarithmic-functions/principal-logarithm-holomorphic.md)
- [Stirling expansion in a complex sector](../../singularity-analysis/transfer-theorems/sectorial-stirling-expansion.md)
- [Recurrence of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)

## Sources

The reality condition on $a(1)$ follows the authors’ correction to p. 670. In using (58), the bound on the real part of the exponent is distinct from the bound on its modulus in Lemma IX.2; the printed modulus comparison need not hold when $a(1)$ is negative.

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.7.1, Theorem IX.11(i)–(ii), Eqs. (56)–(59) and final uniform coefficient estimate, pp. 669–670; §IX.5, Theorem IX.8, Eqs. (28)–(30), pp. 645–646](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [book errata](https://ac.cs.princeton.edu/errata), p. 670, real exponent at the unmarked point.
- Flajolet and Sedgewick, [Proposition III.1, Eqs. (8)–(9), p. 157; §IX.1, horizontal coefficient series and its normalisation, p. 617](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [Theorem VI.1, power-model coefficient expansion and its proof, pp. 381–384](https://ac.cs.princeton.edu/home/AC.pdf).
