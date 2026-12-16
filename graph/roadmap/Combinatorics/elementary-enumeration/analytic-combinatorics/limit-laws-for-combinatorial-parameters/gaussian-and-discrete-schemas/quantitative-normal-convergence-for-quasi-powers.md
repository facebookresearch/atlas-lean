# Quantitative normal convergence for quasi-powers

Let $X_n$ be random variables with values in $\mathbb Z_{\ge0}$ and [probability generating functions](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md) $p_n$. Suppose that, uniformly on a fixed complex neighbourhood of $u=1$, the convergent PGF series satisfy

$$p_n(u)=A(u)B(u)^{\beta_n}\bigl(1+O(\kappa_n^{-1})\bigr),$$

where $\beta_n,\kappa_n\to+\infty$, $A$ and $B$ are holomorphic there with $A(1)=B(1)=1$, the power uses the branch of $\log B$ that is zero at $1$, and the [analytic variance](analytic-mean-and-variance.md) satisfies $v(B)>0$. Write $\Phi$ for the [standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md). Then, as $n\to\infty$, uniformly for $x\in\mathbb R$,

$$\mathbb P\Bigl(\frac{X_n-\mathbb E X_n}{\sqrt{\operatorname{Var}X_n}}\le x\Bigr)=\Phi(x)+O\Bigl(\frac{1}{\kappa_n}+\frac{1}{\sqrt{\beta_n}}\Bigr),$$

and the same holds with the leading centre $\beta_nm(B)$ and scale $\sqrt{\beta_nv(B)}$ in place of the exact mean and standard deviation.

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)
- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)

## Proof depends on

- [Quantitative normal convergence for quasi-power transforms](normal-convergence-for-quasi-power-transforms.md)
- [Exact standardization for quasi-power transforms](exact-standardization-for-quasi-power-transforms.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)

## Proof outline

With $M_n(s)=p_n(e^s)$, $U(s)=\log B(e^s)$ and $V(s)=\log A(e^s)$, the hypotheses become those of the statements for quasi-power transforms, with $U'(0)=m(B)$ and $U''(0)=v(B)$, and the theorem is their direct application.

## Related topics

- [Mean and variance under a quasi-power approximation](quasi-power-moments.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.5, Theorem IX.8 (the Quasi-powers Theorem), Eqs. (28) and (30), and the sentence after it, pp. 645–646; Note IX.22, pp. 647–648; Eq. (27), p. 645](https://ac.cs.princeton.edu/home/AC.pdf).
