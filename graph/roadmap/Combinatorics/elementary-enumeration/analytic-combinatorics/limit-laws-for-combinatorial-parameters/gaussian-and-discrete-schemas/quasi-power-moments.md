# Mean and variance under a quasi-power approximation

Let $X_n$ have moment generating functions $M_n(s)=\mathbb E e^{sX_n}$ finite on a common real interval $(-r,r)$, $r>0$, with holomorphic extensions to $|s|<r$. Let $U,V$ be holomorphic on $|s|\le r$ and $\beta_n,\kappa_n\to+\infty$. Suppose, uniformly in $|s|<r$,

$$M_n(s)=\exp(\beta_n U(s)+V(s))(1+O(\kappa_n^{-1})).$$

Then

$$\mathbb E X_n=\beta_n U'(0)+V'(0)+O(\kappa_n^{-1}),\qquad \operatorname{Var}X_n=\beta_n U''(0)+V''(0)+O(\kappa_n^{-1}).$$

For $X_n$ on $\mathbb Z_{\ge0}$, the alternative hypothesis is that its convergent PGF series satisfy $p_n(u)=A(u)B(u)^{\beta_n}(1+O(\kappa_n^{-1}))$ uniformly on a fixed complex neighbourhood of $1$. Here $A,B$ are holomorphic there, $A(1)=B(1)=1$, and the power uses the branch of $\log B$ that is zero at $1$. The same formulas in this case use $m(B),v(B)$ in place of $U'(0),U''(0)$ and $m(A),v(A)$ in place of $V'(0),V''(0)$.

## Depends on

- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)
- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [Cauchy's estimate for the coefficients of the Cauchy power series](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.5, Theorem IX.8, Eqs. (28)–(29), p. 645; Lemma IX.1, Eqs. (31)–(32) and its Cauchy differentiation argument, p. 646; Note IX.21, p. 647; §IX.4.2, p. 639 (transform convention)](https://ac.cs.princeton.edu/home/AC.pdf).
- Pinned Mathlib implementation inputs: [deriv_cgf_zero and iteratedDeriv_two_cgf_eq_integral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Moments/MGFAnalytic.lean).
