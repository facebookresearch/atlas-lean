# Schwartz–Zippel bound by total degree

Let $R$ be a commutative integral domain with decidable equality, $n\ge0$, and $f\ne0$ a polynomial in $n$ variables over $R$. For every finite subset $S\subset R$,

$$
\frac{\#\{x\in S^n:f(x)=0\}}{|S|^n}
\;\le\;\frac{\deg_{\mathrm{tot}} f}{|S|}.
$$

The quotients are in the nonnegative rationals, with division by zero equal to zero and $|S|^0=1$. When $S$ is nonempty, the left side is the probability of a zero under independent uniform choices from $S$. In particular, taking $S$ to be a finite field uses the size of the whole field in the denominator.

## Sources

- Mathlib, [`MvPolynomial.schwartz_zippel_totalDegree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/SchwartzZippel.lean#L187-L202), the finite-set counting form over an integral domain.
- F. Eisenbrand, [*Randomized Algorithms*, Lecture 5](https://www.epfl.ch/labs/disopt/wp-content/uploads/2018/09/lec5.pdf), October 22, 2014, Lemma 1, for the probability formulation over a field.
