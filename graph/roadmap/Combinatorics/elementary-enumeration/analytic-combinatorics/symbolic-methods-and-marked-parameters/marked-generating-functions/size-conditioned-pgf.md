# Probability generating function at a fixed size

Let $H\in\mathbb Q[u][[t]]$ be the ordinary or exponential marked series of a combinatorial class $(X,w)$ with scalar parameter $\xi:X\to\mathbb N$. Fix $n\in\mathbb N$ with $X_n$ nonempty. Equip the finite subtype $X_n=\{x\in X:w(x)=n\}$ with the discrete σ-algebra, and let $\mu_n$ be the measure of its uniform probability mass function (`PMF.uniformFintype`). For $P_n=[t^n]H$, the real-valued probability generating function (`MathlibExt.Probability.pgf`) of $\xi|_{X_n}$ under $\mu_n$ satisfies

$$\operatorname{pgf}_{\mu_n}(\xi|_{X_n})(s)=\frac{P_n(s)}{P_n(1)}\qquad(s\in\mathbb R).$$

On the right, evaluate $P_n$ after embedding its rational coefficients in $\mathbb R$. The denominator is $|X_n|/\omega_n>0$, with $\omega_n=1$ or $n!$ according to the series.

## Depends on

- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Exponential generating function of a marked class](exponential-marked-series.md)
- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Uniform distribution on a finite type](../../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)

## Proof depends on

- [Specialising a marked series to size counts](forgetting-marks.md)
- [Expectation under the uniform distribution](../../../../../Probability/distributions/discrete/expectation-under-a-probability-mass-function/expect-uniform-of-fintype.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Eq. (7), p. 156, and Proposition III.1 and Eqs. (8)–(9), p. 157](https://ac.cs.princeton.edu/home/AC.pdf).
