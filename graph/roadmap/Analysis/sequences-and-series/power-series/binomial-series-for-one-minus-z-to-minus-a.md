# Binomial series for $(1-z)^{-a}$

For a complex number $b$ and an integer $n\ge0$, write $\binom{b}{n}=\frac{b(b-1)\cdots(b-n+1)}{n!}$, with $\binom{b}{0}=1$. Let $a$ be any complex number, and let $(1-z)^a=\exp(a\operatorname{Log}(1-z))$ for $|z|<1$, with the principal logarithm. Then the power series

$$
\sum_{n\ge0}\binom{a+n-1}{n}z^n
$$

has radius of convergence at least $1$, and for every complex $z$ with $|z|<1$ it converges to $\dfrac{1}{(1-z)^a}$.

## Sources

- Mathlib, `Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero` in `Mathlib.Analysis.Analytic.Binomial`, at the pinned commit <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Binomial.lean#L154-L156>, with the coefficients `Ring.choose` of `Mathlib.RingTheory.Binomial`.
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, §VI.2, the display before (11), $[z^n](1-z)^{-\alpha}=\binom{n+\alpha-1}{n}$ for general $\alpha$, printed p. 380. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
