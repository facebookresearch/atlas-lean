# Efficient labor allocation along a supply chain

Let $\alpha \in (0, 1)$, let $z_0, z_1, \dots > 0$ satisfy $\sum_n\alpha^n|\log z_n| < \infty$, and let $l > 0$. For labor allocations $(l_n)_{n \ge 0}$ with $l_n > 0$ and $\sum_nl_n \le l$, let

$$c\bigl((l_n)\bigr) = \prod_{n=0}^\infty\Bigl(\frac{z_n\,l_n^{1-\alpha}}{\alpha^{\alpha}(1-\alpha)^{1-\alpha}}\Bigr)^{\alpha^n} \in [0, \infty),$$

the infinite product being understood through the series of logarithms, which converges or diverges to $-\infty$.

**Theorem.** The maximum of $c$ over such allocations is $l\prod_{n=0}^\infty z_n^{\alpha^n}$. It is attained exactly at $l_n = (1-\alpha)\alpha^nl$.

**Proof.** Put $w_n = (1-\alpha)\alpha^n$, so that $w_n > 0$ and $\sum_nw_n = 1$. Using $\sum_n\alpha^n = \frac{1}{1-\alpha}$,

$$\log c = \sum_n\alpha^n\log z_n - \frac{\alpha\log\alpha + (1-\alpha)\log(1-\alpha)}{1-\alpha} + \sum_nw_n\log l_n.$$

Here $\sum_nw_n\log l_n$ is a well-defined element of $[-\infty, \log l]$, because $\log l_n \le \log l$.

Write $p_n = l_n/l$, so that $\sum_np_n \le 1$. By Gibbs' inequality, $\sum_nw_n\log p_n \le \sum_nw_n\log w_n$, with equality if and only if $p_n = w_n$ for all $n$. Indeed, $\log t \le t - 1$ gives $\sum_nw_n\log(p_n/w_n) \le \sum_n(p_n - w_n) \le 0$, with equality only if $p_n = w_n$. Hence the maximum is attained exactly at $l_n = w_nl$, where

$$\sum_nw_n\log l_n = \log l + \log(1-\alpha) + (1-\alpha)\log\alpha\sum_nn\alpha^n = \log l + \log(1-\alpha) + \frac{\alpha\log\alpha}{1-\alpha}.$$

Substituting, the constant terms cancel:

$$-\frac{\alpha\log\alpha}{1-\alpha} - \log(1-\alpha) + \log(1-\alpha) + \frac{\alpha\log\alpha}{1-\alpha} = 0.$$

So $\log c = \sum_n\alpha^n\log z_n + \log l$. ∎

In the source, this is the planner's problem for a single supply chain, and it shows that each entrepreneur's efficiency in a countably stable equilibrium equals that of its best chain, $\sup_\omega\prod_nz_n(\omega)^{\alpha^n}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Oberfield, "A theory of input–output architecture", *Econometrica* 86(2):559–589, 2018, <https://doi.org/10.3982/ECTA10731>: Section 2.4, the discussion of efficiency after Proposition 1. Page 570.
