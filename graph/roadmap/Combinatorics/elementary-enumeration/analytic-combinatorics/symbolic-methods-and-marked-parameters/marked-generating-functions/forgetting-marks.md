# Specialising a marked series to size counts

Let $H\in\mathbb Q[u_1,\ldots,u_d][[t]]$ be the ordinary or exponential marked series of $(X,w,\xi)$. Write $P_n=[t^n]H$, with $\omega_n=1$ in the ordinary case and $\omega_n=n!$ in the exponential case. Evaluating each coefficient polynomial at the all-ones vector $\boldsymbol 1$ gives a series in $\mathbb Q[[t]]$ with

$$[t^n]H(t,\boldsymbol 1)=P_n(\boldsymbol 1)=\frac{|X_n|}{\omega_n}\qquad(n\in\mathbb N).$$

## Depends on

- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Exponential generating function of a marked class](exponential-marked-series.md)
- [Counting sequence of a combinatorial class](../ordinary-symbolic-method/counting-sequence.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.3.1, discussion after Eq. (17), p. 164; scalar size counts in §III.2, p. 157](https://ac.cs.princeton.edu/home/AC.pdf).
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`PowerSeries.map` and `coeff_map`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L465-L477) and [`MvPolynomial.eval`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Eval.lean#L254-L266).
