# Identification of Dirichlet limits by left primitives

**Lemma (Teschl, §2.3, interval example (ii), p. 78).** Let $(f_n)_{n\ge 1}$ be a sequence in $C^2([0,\pi];\mathbb C)$ with $f_n(0)=f_n(\pi)=0$ for every $n\ge 1$. Write $L^2(0,\pi)$ for the complex Lebesgue space with norm $\|g\|_2=(\int_0^\pi |g(t)|^2\,dt)^{1/2}$. Suppose $f,h\in L^2(0,\pi)$, with $f_n\to f$ and $f_n'\to h$ in that norm. Then $f_n$ converges uniformly on $[0,\pi]$ to the absolutely continuous function

$$
F(x)=\int_0^x h(t)\,dt,\qquad x\in[0,\pi].
$$

The function $F$ satisfies $F(0)=F(\pi)=0$ and $F'=h$ almost everywhere. Also, $F=f$ almost everywhere, so $F$ represents the $L^2(0,\pi)$ class $f$.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Proof

By Cauchy–Schwarz, $\int_0^\pi |h(t)|\,dt\le\sqrt{\pi}\,\|h\|_2$, so $h$ is integrable. The fundamental theorem of calculus for absolutely continuous functions gives that its primitive $F$ is absolutely continuous and $F'=h$ almost everywhere. Each $f_n$ is continuously differentiable and hence absolutely continuous on the closed interval. The same theorem, together with $f_n(0)=0$, gives $f_n(x)=\int_0^x f_n'(t)\,dt$.

For every $x\in[0,\pi]$, Cauchy–Schwarz on $[0,x]$ gives

$$
|f_n(x)-F(x)|=\left|\int_0^x (f_n'(t)-h(t))\,dt\right|\le\sqrt{x}\,\|f_n'-h\|_2\le\sqrt{\pi}\,\|f_n'-h\|_2.
$$

The last bound tends to zero independently of $x$, so $f_n\to F$ uniformly and both endpoint values pass to $F$. Moreover, $\|f_n-F\|_2\le\sqrt{\pi}\,\sup_{0\le x\le\pi}|f_n(x)-F(x)|\to0$. By uniqueness of the $L^2$ limit, $F=f$ almost everywhere.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=90), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.3, interval example (ii), (2.55) and the argument immediately following it, p. 78; §2.7, (2.117)–(2.118) and the differentiation statement following (2.117), p. 95, and Problem 2.34, p. 97.
