# Hausdorff–Young inequality for Schwartz functions

Let $n$ be a natural number and let
$\mathcal{F}$ be the Fourier transform on $\mathbb{R}^n$,
$\mathcal{F}f(\xi) = \int_{\mathbb{R}^n} f(x) e^{-2\pi i \langle x, \xi \rangle}\, dx$. There is a
constant $C > 0$ such that for all $p, p' \in [0, \infty]$ with $p \le 2$ and
$\frac{1}{p} + \frac{1}{p'} = 1$ (which forces $1 \le p$, and $p' = \infty$ when $p = 1$) and
every complex-valued Schwartz function $f$ on $\mathbb{R}^n$,
$\|\mathcal{F}f\|_{L^{p'}} \le C \|f\|_{L^p}$, where the $L^p$ norms are taken with respect to
Lebesgue measure on $\mathbb{R}^n$.

The source states the range as $1 \le p \le 2$; since the lower bound follows from
$\frac{1}{p} + \frac{1}{p'} = 1$, the source statement is the special case with $1 \le p$ also
assumed.

## Sources

- MA-ProofBench (L. Pu et al., arXiv:2606.13782), Level II (Operator theory; General theory of linear operators), problem `ma_proofbench_l2_84`.
