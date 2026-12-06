# Talagrand's variance inequality on the Boolean cube

For every function $f : \{-1, 1\}^n \to \mathbb{R}$, the variance of $f$ under the uniform measure is bounded by a constant times $\sum_{i=1}^n \|D_i f\|_2^2 / (1 + \ln(\|D_i f\|_2 / \|D_i f\|_1))$, sharpening Poincaré's inequality and directly implying the KKL theorem.

## Statement

There exists an absolute constant $C > 0$ such that for every integer $n \ge 1$ and every function $f : \{-1, 1\}^n \to \mathbb{R}$, letting $D_i f(x) = \frac{1}{2}(f(x^{(i \mapsto 1)}) - f(x^{(i \mapsto -1)}))$ denote the $i$-th discrete derivative and taking norms under the uniform probability measure on $\{-1, 1\}^n$,

$$
\operatorname{Var}(f) \le C \sum_{i=1}^{n} \frac{\|D_i f\|_2^2}{1 + \ln\bigl(\|D_i f\|_2 / \|D_i f\|_1\bigr)},
$$

with the convention that summands with $D_i f \equiv 0$ contribute $0$ (note $\|D_i f\|_2 \ge \|D_i f\|_1 > 0$ whenever $D_i f \not\equiv 0$, so the denominator is strictly positive).

## Proof

Write the variance in integral form

$$
\operatorname{Var}(f) = \sum_{i=1}^{n} \int_0^1 \langle D_i f, T_\rho D_i f \rangle \, d\rho
$$

(by differentiating $\sum_{S \ne \emptyset} \rho^{|S|} \widehat{f}(S)^2$ with respect to $\rho$ and using $\widehat{D_i f}(S) = \widehat{f}(S \cup \{i\})$ for $i \notin S$). By Bonami–Beckner $(q, 2)$-hypercontractivity with noise parameter $\sqrt{\rho}$ and $q(\rho) = 1 + \rho \in (1, 2]$ (since $\sqrt{\rho} = \sqrt{q - 1}$), together with Hölder's inequality,

$$
\langle D_i f, T_\rho D_i f \rangle = \|T_{\sqrt{\rho}} D_i f\|_2^2 \le \|D_i f\|_{1 + \rho}^2 \le \|D_i f\|_1^{2(1-\rho)/(1+\rho)} \|D_i f\|_2^{4\rho/(1+\rho)}.
$$

Integrating this bound over $\rho \in [0, 1]$ yields an explicit constant multiple of $\|D_i f\|_2^2 / (1 + \ln(\|D_i f\|_2 / \|D_i f\|_1))$. For Boolean-valued $f : \{-1,1\}^n \to \{-1,1\}$, $\|D_i f\|_2^2 = \|D_i f\|_1 = \mathrm{Inf}_i(f)$, immediately recovering the KKL bound

$$
\max_{1 \le i \le n} \mathrm{Inf}_i(f) = \Omega\!\left(\operatorname{Var}(f) \frac{\log n}{n}\right).
$$

## Depends on

- [KKL inequality with constant $2$ at $p = 1/2$](../../../../Combinatorics/boolean-functions/kahn-kalai-linial-inequality/a-damped-kkl-inequality-under-p-biased-measures/fpe-kkl-gain-at-half.md)

## Proof depends on

- [Hypercontractivity Theorem (Bonami–Beckner)](../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/hypercontractivity-theorem.md)

## Sources

- M. Talagrand, "On Russo's approximate zero-one law", *The Annals of Probability* 22(3):1576–1587, 1994, Theorem 1.5, [https://doi.org/10.1214/aop/1176988612](https://doi.org/10.1214/aop/1176988612).
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, [https://doi.org/10.1017/CBO9781139814782](https://doi.org/10.1017/CBO9781139814782).
