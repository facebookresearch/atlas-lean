# Translations of an L¹-convergent sequence are uniformly L¹-continuous

Let $n \ge 1$, and let $u$ and $u_1, u_2, \dots$ be Lebesgue integrable functions on $\mathbb{R}^n$ with
$\int_{\mathbb{R}^n} |u_k(x) - u(x)| \, dx \to 0$ as $k \to \infty$. Then for every sequence $(y_m)_{m \ge 1}$ in
$\mathbb{R}^n$ with $y_m \to 0$,

$$
\sup_{k \ge 1} \int_{\mathbb{R}^n} |u_k(x + y_m) - u_k(x)| \, dx \to 0 \qquad (m \to \infty).
$$

For the constant sequence $u_k = u$ this is the continuity of translation in $L^1(\mathbb{R}^n)$ at the zero shift.

## Depends on

None.

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- Translation invariance of the Lebesgue integral on $\mathbb{R}^n$.

## Sources

- J. Kinnunen, [*Real Analysis*](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=33), Aalto University, 2026, §1.7, Theorem 1.61 and its proof, p. 30: continuity of translation in $L^p(\mathbb{R}^n)$ for one function, $1 \le p < \infty$, proved by approximation with a continuous compactly supported function.
- T. Gallouët, R. Herbin and J.-C. Latché, On the weak consistency of finite volumes schemes for conservation laws on general meshes, *SeMA Journal* 76 (2019) 581–594, <https://doi.org/10.1007/s40324-019-00194-x>, read in the authors' version in the HAL open archive ([hal-02055794v2](https://hal.science/hal-02055794v2)), Remark 4.1, p. 8 of that version: uniformly bounded seminorms on a Banach space that tend to zero on a dense subspace tend to zero uniformly along every convergent sequence. The statement above is the case $B = L^1(\mathbb{R}^n)$ with the seminorms $u \mapsto \int |u(x + y_m) - u(x)| \, dx$, which are at most $2 \|u\|_{L^1}$ by translation invariance and tend to zero for every $u$ by the theorem of Kinnunen above with $p = 1$. Section 4, property (4.1), p. 6, states the same uniform property for a convergent sequence in $L^1(\Omega)$, as the property on which the original proof of the Lax–Wendroff theorem relies.
