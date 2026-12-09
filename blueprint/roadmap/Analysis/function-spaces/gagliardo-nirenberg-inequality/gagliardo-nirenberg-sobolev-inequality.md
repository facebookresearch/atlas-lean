# Gagliardo–Nirenberg–Sobolev inequality

For any $C^1$ compactly supported function $u : E \to F$ between finite-dimensional real normed spaces ($n = \dim E > 0$) and $1 \le p$ with $(p')^{-1} = p^{-1} - n^{-1}$, the $L^{p'}$ norm of $u$ is bounded by $C \|Du\|_{L^p}$.

Let $E$ be a finite-dimensional real normed space of dimension $n > 0$ equipped with a Haar measure $\mu$, let $F$ be a finite-dimensional real normed space, and let real exponents $p, p' \ge 0$ satisfy $1 \le p$ and $(p')^{-1} = p^{-1} - n^{-1}$ (with the convention $0^{-1} = 0$, so that $p = n$, $p' = 0$ is also allowed, in which case the left side is $0$).

Then there exists a constant $C = C(E, F, \mu, p) > 0$ such that every continuously differentiable compactly supported function $u : E \to F$ satisfies

$$\|u\|_{L^{p'}(\mu)} \le C \|Du\|_{L^p(\mu)}.$$

## Remarks

The source's claims beyond the statement above. Evans, §5.6.1, Theorem 1 (Gagliardo–Nirenberg–Sobolev inequality): "Assume $1 \le p < n$. There exists a constant $C$, depending only on $p$ and $n$, such that $\|u\|_{L^{p^*}(\mathbb{R}^n)} \le C \|Du\|_{L^p(\mathbb{R}^n)}$ for all $u \in C^1_c(\mathbb{R}^n)$", where the source's Sobolev conjugate of $p$ is "$p^* := \frac{np}{n-p}$".

## Sources

- L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS Graduate Studies in Mathematics 19 (2010), §5.6.1, Theorem 1, [DOI: 10.1090/gsm/019](https://doi.org/10.1090/gsm/019).
- E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton University Press (1970), Ch. V, §1, Theorem 1, [DOI: 10.1515/9781400883882](https://doi.org/10.1515/9781400883882).
