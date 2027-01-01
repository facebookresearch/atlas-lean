# The inf-convolution with a distance penalty is Lipschitz

Let $X$ be a metric space with metric $d$, and let $f : X \to [0,\infty]$ satisfy $f(p) < \infty$
for at least one $p \in X$. For a natural number $n$ and $x \in X$ let

$$
g_n(x) = \inf\{f(p) + n\,d(x,p) : p \in X\} \in [0,\infty].
$$

Then $|g_n(x) - g_n(y)| \le n\,d(x,y)$ for every natural number $n$ (including $n = 0$) and all
$x, y \in X$.

Each $g_n(x)$ is finite, since $g_n(x) \le f(p) + n\,d(x,p)$ for the point $p$ with
$f(p) < \infty$, so the difference is one of real numbers.

## Sources

- MA-ProofBench (L. Pu et al., arXiv:2606.13782), Level I (Functional analysis; Nonlinear functional analysis), problem `ma_proofbench_l1_36`.

The source assumes $f$ is lower semicontinuous; the general case without lower semicontinuity is derived here.
