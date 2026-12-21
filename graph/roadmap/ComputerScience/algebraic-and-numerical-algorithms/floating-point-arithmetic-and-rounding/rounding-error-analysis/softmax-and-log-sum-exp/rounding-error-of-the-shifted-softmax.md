# Rounding error of the shifted softmax

Fix $n \ge 1$ and $x \in \mathbb{R}^n$. Let $x_{\max} = \max_i x_i$, attained at an index $k$, so $a = x_k = x_{\max}$; let $x_{\min} = \min_i x_i$ and $g = \operatorname{softmax}(x)$. Consider the following evaluation in floating-point arithmetic with unit roundoff $u$: compute $w_i = \exp(x_i - a)$ for every $i$; add the weights $w_i$ with $i \ne k$ one at a time, in any order, to get $s$; compute $d = \mathrm{fl}(1 + s)$ once; then compute each $\hat g_i = \mathrm{fl}(w_i / d)$. The arithmetic model is that every subtraction, addition and division, and every evaluation of $\exp$ at its computed argument, returns its exact result multiplied by $1 + \delta$ for some $\delta$ with $|\delta| \le u$, where different operations may have different $\delta$.

Then there are constants $C \ge 0$ and $u_0 > 0$, depending only on $n$ and $x$, such that for every $u \in (0, u_0]$ and every evaluation satisfying the model, the computed $\hat g$ satisfies

$$\frac{\|g - \hat g\|_\infty}{\|g\|_\infty} \le \bigl(n + 2 + 2(x_{\max} - x_{\min})\bigr)u + C u^2 .$$

That is, the bound holds up to a remainder that is $O(u^2)$ as $u \to 0$ with $n$ and $x$ fixed, uniformly over all rounding errors allowed by the model. The statement gives no explicit value of $C$, and it concerns this two-pass evaluation, not the one-pass online recurrence.

## Remarks

**The source's version.** In Theorem 4.3 (Shifted softmax algorithm), Blanchard, Higham and Higham bound the relative error of the output $\widehat{g}$ of their Algorithm 4.1 by $\frac{\|g-\widehat{g}\|_{\infty}}{\|g\|_{\infty}} \leqslant \big(n + 2 + 2(x_{\max}- x_{\min})\big) u + \mathcal{O}(u^2)$ (Section 4, (4.11)). They work in the standard model of floating-point arithmetic (Section 1, (1.7)) and take the computed exponential to have relative error at most $u$ (Section 2, (2.3); Section 3, (3.1)). Section 3 rules out overflow and underflow throughout. For the shifted evaluation, Section 4 notes that Algorithm 4.1 cannot overflow, and that an exponential which underflows can only be a summand added to 1 in (4.1); such a summand is negligible, so the underflow does no harm. Algorithm 4.1 adds the weights in index order (`for i = 1:n`, skipping $i = k$); that order is the source's computation, not a restriction of the statement.

## Sources

- P. Blanchard, D. J. Higham and N. J. Higham, "Accurately computing the log-sum-exp and softmax functions", *IMA Journal of Numerical Analysis* 41(4), 2021; MIMS EPrint 2019.16, Algorithm 4.1 (lines 1–10) and Theorem 4.3, under the standard model (1.7) of its Section 1, with the exponential's relative error bounded by $u$ (Section 2, (2.3); Section 3, (3.1)).
