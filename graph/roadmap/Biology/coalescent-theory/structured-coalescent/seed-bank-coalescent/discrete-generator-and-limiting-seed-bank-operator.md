# Discrete generator and limiting seed-bank operator

Fix a positive integer $c$ and a real number $K>0$. For each positive integer $N$ for which $M=N/K$ is a positive integer and $c\le\min(N,M)$, consider the [Wright–Fisher model with a geometric seed bank](wright-fisher-model-with-geometric-seed-bank.md) with $\varepsilon=c/N$ and $\delta=c/M=cK/N$.

For a real-valued function $f\in C^3([0,1]^2)$, the rescaled discrete generator is defined at $(x,y)\in I^N\times I^M$ by

$$
A^Nf(x,y)
=
N\,\mathbb E_{x,y}\bigl[f(X_1^N,Y_1^M)-f(x,y)\bigr].
$$

The limiting differential operator on $C^3([0,1]^2)$ is defined for every $(x,y)\in[0,1]^2$ by

$$
Af(x,y)
=
c(y-x)\,\partial_xf(x,y)
+cK(x-y)\,\partial_yf(x,y)
+\frac12x(1-x)\,\partial_x^2f(x,y).
$$

The symbols $\partial_x$, $\partial_y$ and $\partial_x^2$ denote the first partial derivatives in the indicated coordinates and the second partial derivative in the first coordinate.

## Depends on

- [Wright–Fisher model with a geometric seed bank](wright-fisher-model-with-geometric-seed-bank.md)

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, “A new coalescent for seed-bank models”, Ann. Appl. Probab. 26(2) (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, <https://arxiv.org/abs/1411.4747>, Section 2.1, the scaling assumptions preceding Proposition 2.4, Proposition 2.4, and the paragraph following Corollary 2.5.
