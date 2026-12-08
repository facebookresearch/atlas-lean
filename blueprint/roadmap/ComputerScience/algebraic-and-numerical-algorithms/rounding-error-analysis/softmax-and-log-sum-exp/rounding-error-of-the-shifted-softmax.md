# Rounding error of the shifted softmax

Fix $n \ge 1$ and $x \in \mathbb{R}^n$. Let $x_{\max} = \max_i x_i$, attained at an index $k$, so $a = x_k = x_{\max}$; let $x_{\min} = \min_i x_i$ and $g = \operatorname{softmax}(x)$. Consider the following evaluation in floating-point arithmetic with unit roundoff $u$: compute $w_i = \exp(x_i - a)$ for every $i$, then $s = \sum_{i \ne k} w_i$ by adding the $w_i$ one at a time, then $\hat g_i = w_i / (1 + s)$. The arithmetic model is that every subtraction, addition and division, and every evaluation of $\exp$ at its computed argument, returns its exact result multiplied by $1 + \delta$ for some $\delta$ with $|\delta| \le u$, where different operations may have different $\delta$.

Then there are constants $C \ge 0$ and $u_0 > 0$, depending only on $n$ and $x$, such that for every $u \in (0, u_0]$ and every evaluation satisfying the model, the computed $\hat g$ satisfies

$$\frac{\|g - \hat g\|_\infty}{\|g\|_\infty} \le \bigl(n + 2 + 2(x_{\max} - x_{\min})\bigr)u + C u^2 .$$

That is, the bound holds up to a remainder that is $O(u^2)$ as $u \to 0$ with $n$ and $x$ fixed, uniformly over all rounding errors allowed by the model. The statement gives no explicit value of $C$, and it concerns this two-pass evaluation, not the one-pass online recurrence.

## Remarks

**The source's version.** Blanchard, Higham and Higham state, in Theorem 4.3 (Shifted softmax algorithm): "The computed $\widehat{g}$ from Algorithm 4.1 satisfies $\frac{\|g-\widehat{g}\|_{\infty}}{\|g\|_{\infty}} \leqslant \big(n + 2 + 2(x_{\max}- x_{\min})\big) u + \mathcal{O}(u^2)$" (display set inline) (Section 4, (4.11)), under "the standard model of floating-point arithmetic" (Section 1, (1.7)), with the exponential's relative error bounded by $u$ (Section 2, (2.3); Section 3, (3.1)). On underflow they write: "Throughout this section we assume that there is no overflow or underflow." (Section 3), and, for the shifted evaluation, "Algorithm 4.1 avoids overflow. If underflow occurs in the exponential then it is in a term in the sum added to 1 in (4.1), so that term is negligible and the underflow is harmless." (Section 4).

## Depends on

- [Softmax](../../../machine-learning/attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)

## Proof depends on

- [Softmax](../../../machine-learning/attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)

The proof is a direct perturbation analysis of the displayed evaluation under its per-operation error model.

## Sources

- P. Blanchard, D. J. Higham and N. J. Higham, "Accurately computing the log-sum-exp and softmax functions", *IMA Journal of Numerical Analysis* 41(4), 2021; MIMS EPrint 2019.16, Algorithm 4.1 (lines 1–10) and Theorem 4.3, under the standard model (1.7) of its Section 1, with the exponential's relative error bounded by $u$ (Section 2, (2.3); Section 3, (3.1)).
