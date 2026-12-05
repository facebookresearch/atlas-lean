# Exponential moment of the square of a sub-Gaussian variable

Let $\mu$ be a [probability measure](../../foundations/probability-measures/is-probability-measure.md) and $X$ a real
function with a
[sub-Gaussian moment-generating function](../sub-gaussian-random-variables-and-tail-bounds/has-subgaussian-mgf.md)
with parameter $c \ge 0$: for every real $t$, $e^{tX}$ is integrable and its expectation is at most $e^{ct^2/2}$. Then
for every real $s \ge 0$ with $2sc < 1$, $e^{sX^2}$ is integrable and its expectation is at most

$$
\frac{1}{\sqrt{1 - 2sc}}.
$$

## Remarks

The range includes $s = 0$ and $c = 0$.

## Proof sketch

Write $e^{sy^2} = \mathbb{E}_g\big[e^{\sqrt{2s}\,y g}\big]$ for a standard Gaussian $g$ independent of $X$, exchange
the two expectations by Tonelli's theorem, and apply the sub-Gaussian bound at $t = \sqrt{2s}\,g$; what remains is the
Gaussian integral $\mathbb{E}\big[e^{scg^2}\big] = (1 - 2sc)^{-1/2}$.

## Sources

- D. Hsu, S. M. Kakade and T. Zhang, "A tail inequality for quadratic forms of subgaussian random vectors",
  Electronic Communications in Probability 17 (2012), 1–6, <https://doi.org/10.1214/ECP.v17-2079>: Remark 2 of
  arXiv:1110.2842 (p. 3), with one coordinate, $A = 1$ and $\mu = 0$, gives
  $\mathbb{E}\big[e^{sX^2}\big] \le \mathbb{E}\big[e^{scg^2}\big]$ by this proof, and the proof of its Lemma 1 (p. 5),
  with $\beta = 0$, evaluates the Gaussian integral as $(1 - 2sc)^{-1/2}$.
