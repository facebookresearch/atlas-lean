# Gagliardo–Nirenberg–Sobolev inequality

For any $C^1$ compactly supported function $u : E \to F$ between finite-dimensional real normed spaces ($n = \dim E > 0$) and $1 \le p < n$ with $(p')^{-1} = p^{-1} - n^{-1}$, the $L^{p'}$ norm of $u$ is bounded by $C \|Du\|_{L^p}$.

Let $E$ be a finite-dimensional real normed space of dimension $n > 0$ equipped with a Haar measure $\mu$, let $F$ be a finite-dimensional real normed space, and let real exponents $p, p' \ge 0$ satisfy $1 \le p$ and $(p')^{-1} = p^{-1} - n^{-1}$ (so $p < n$ and $p' = np/(n - p)$).

Then there exists a constant $C = C(E, F, \mu, p) > 0$ such that every continuously differentiable compactly supported function $u : E \to F$ satisfies

$$\|u\|_{L^{p'}(\mu)} \le C \|Du\|_{L^p(\mu)}.$$

## Remarks

The source's version (Evans, §5.6.1, Theorem 1): assume $1 \le p < n$. There is a constant $C$, depending only on $p$ and $n$, such that $\|u\|_{L^{p^*}(\mathbb{R}^n)} \le C \|Du\|_{L^p(\mathbb{R}^n)}$ for all $u \in C^1_c(\mathbb{R}^n)$, where $p^* = np/(n - p)$. The statement above generalizes it to a finite-dimensional $E$ with a Haar measure and $F$-valued $u$.

In dimension $n = 3$ with $p = 2$ and $F = \mathbb{C}$, the critical conjugate exponent is $p' = 6$, yielding the $\dot{H}^1(\mathbb{R}^3) \hookrightarrow L^6(\mathbb{R}^3)$ embedding $\|u\|_{L^6(\mathbb{R}^3)} \le C_3 \|\nabla u\|_{L^2(\mathbb{R}^3)}$.

## Sources

- L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS Graduate Studies in Mathematics 19 (2010), §5.6.1, Theorem 1, [DOI: 10.1090/gsm/019](https://doi.org/10.1090/gsm/019).
- E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton University Press (1970), Ch. V, §1, Theorem 1, [DOI: 10.1515/9781400883882](https://doi.org/10.1515/9781400883882).
