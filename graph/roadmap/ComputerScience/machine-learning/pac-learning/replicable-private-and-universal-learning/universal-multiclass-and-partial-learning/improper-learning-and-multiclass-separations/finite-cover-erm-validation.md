# Independent validation by finite-cover empirical risk minimization

Let $X$ and $Y$ be measurable spaces, $D$ a probability law on $X\times Y$, and $\ell:Y\times Y\to[0,1]$ a measurable loss with prediction in its first argument. Let $C$ be a possibly random nonempty set of measurable predictors $X\to Y$ with $|C|\le K$ almost surely, for an integer $K\ge 1$. Independently of $C$, draw $m$ independent labeled examples $(x_i,y_i)$ from $D$. Write $R_D(g)=\mathbb E_{(x,y)\sim D}[\ell(g(x),y)]$, and let $\widehat g$ be a measurable choice of minimizer over $C$ of $m^{-1}\sum_{i=1}^m\ell(g(x_i),y_i)$.

For $0<\varepsilon,\delta<1$, if $m\ge\lceil 2\varepsilon^{-2}\log(2K/\delta)\rceil$, where $\log$ is the natural logarithm, then with probability at least $1-\delta$,

$$
R_D(\widehat g)\le\min_{g\in C}R_D(g)+\varepsilon.
$$

## Depends on

- [Learners and proper outputs for a general loss](../../../agnostic-pac-learning-and-uniform-convergence/learners-and-proper-outputs.md)
- [Expected risk](../../../../generalization-bounds-and-concentration/risk.md)

## Proof depends on

None.

## Sources

- M. Hopkins, D. M. Kane, S. Lovett, and G. Mahajan, "Realizable learning is all you need", TheoretiCS 3 (2024), Article 2, doi:10.46298/theoretics.24.2, proof of Theorem 2.2, p. 14, and Section 6.1, proof and discussion of Theorem 6.5, pp. 27–28.
