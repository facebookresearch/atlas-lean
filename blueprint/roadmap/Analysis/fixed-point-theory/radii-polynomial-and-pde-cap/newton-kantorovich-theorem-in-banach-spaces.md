# Newton–Kantorovich theorem in Banach spaces

For a Fréchet-differentiable map $F : U \subseteq X \to Y$ between Banach spaces, whenever the initial Newton step $\eta$, inverse-derivative norm $\beta$, and Lipschitz constant $L$ satisfy $h = \beta \eta L \le 1/2$, Newton's iteration converges (quadratically when $h < 1/2$) to a root inside an explicit ball around $x_0$.

**Theorem (Kantorovich).** Let $X$ and $Y$ be Banach spaces, let $U \subseteq X$ be open, let $x_0 \in U$, and let $F : U \to Y$ be Fréchet differentiable on $U$. Assume:

1. $DF(x_0) \in \mathcal{B}(X, Y)$ is boundedly invertible with $\|DF(x_0)^{-1}\|_{\mathcal{B}(Y, X)} \le \beta$ for some $\beta > 0$;
2. the initial Newton step satisfies $\|DF(x_0)^{-1} F(x_0)\|_X \le \eta$ for some $\eta \ge 0$;
3. there exist $R > 0$ and $L > 0$ such that $\overline{B_R(x_0)} \subseteq U$ and $\|DF(x) - DF(y)\|_{\mathcal{B}(X, Y)} \le L \|x - y\|_X$ for all $x, y \in \overline{B_R(x_0)}$;
4. the Kantorovich product satisfies $h := \beta \eta L \le \frac{1}{2}$ and the smaller root $r_- := \frac{1 - \sqrt{1 - 2h}}{\beta L}$ satisfies $r_- \le R$ (setting $r_+ := \frac{1 + \sqrt{1 - 2h}}{\beta L}$).

Then:

- The Newton iterates $x_{n+1} := x_n - DF(x_n)^{-1} F(x_n)$ are well-defined in $\overline{B_{r_-}(x_0)}$ and converge to a root $x_* \in \overline{B_{r_-}(x_0)}$ of $F(x_*) = 0$, with error bound $\|x_n - x_*\|_X \le 2^{1 - n} (2h)^{2^n - 1} \eta$ for all $n \ge 0$.
- The root $x_*$ is unique in $\overline{B_{r_-}(x_0)}$ when $h = 1/2$, and unique in $B_{r_+}(x_0) \cap \overline{B_R(x_0)}$ when $h < 1/2$.

## Depends on

- [Local quadratic convergence of Newton's method](../../numerical-analysis/newton-s-method/newton-method-local-quadratic-convergenc.md)
- [Local convergence of fixed-point iteration](../../numerical-analysis/fixed-point-iteration/local-convergence-of-fixed-point-iteration.md)

## Proof depends on

- [Local quadratic convergence of Newton's method](../../numerical-analysis/newton-s-method/newton-method-local-quadratic-convergenc.md)
- [Local convergence of fixed-point iteration](../../numerical-analysis/fixed-point-iteration/local-convergence-of-fixed-point-iteration.md)

## Sources

- L. V. Kantorovich and G. P. Akilov, *Functional Analysis*, 2nd ed., Pergamon Press (1982), Chapter XVIII, Section 1.5, Theorem 6, pp. 532–538, [DOI:10.1016/b978-0-08-023036-8.50024-2](https://doi.org/10.1016/b978-0-08-023036-8.50024-2).
- J. M. Ortega, *The Newton–Kantorovich theorem*, Amer. Math. Monthly 75(6) (1968), 658–660, [DOI:10.2307/2313800](https://doi.org/10.2307/2313800).
