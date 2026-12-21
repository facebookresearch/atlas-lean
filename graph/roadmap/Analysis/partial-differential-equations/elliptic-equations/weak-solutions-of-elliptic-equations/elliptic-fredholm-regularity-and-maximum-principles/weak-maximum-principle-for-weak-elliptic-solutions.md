# Weak maximum principle for weak solutions of divergence-form elliptic equations

Weak subsolutions in $H^1(U)$ of uniformly elliptic divergence-form equations with bounded measurable coefficients and $c \ge 0$ obey the weak maximum principle in the essential-supremum sense.

Let $U \subseteq \mathbb{R}^n$ be a bounded open set and let $L u = -\sum_{i,j=1}^n (a^{ij} u_{x_i})_{x_j} + \sum_{i=1}^n b^i u_{x_i} + c u$ be uniformly elliptic with $a^{ij}, b^i, c \in L^\infty(U)$ and $c \ge 0$ almost everywhere in $U$. For $u \in H^1(U)$, define the boundary essential supremum

$$
\sup_{\partial U} u = \inf \bigl\{ \ell \in \mathbb{R} : (u - \ell)^+ \in H^1_0(U) \bigr\}
$$

and $\sup_{\partial U} u^+ = \max(\sup_{\partial U} u, 0)$. Suppose $u \in H^1(U)$ is a weak subsolution:

$$
B[u, v] = \int_U \Bigl( \sum_{i,j=1}^n a^{ij} u_{x_i} v_{x_j} + \sum_{i=1}^n b^i u_{x_i} v + c u v \Bigr) dx \le 0
$$

for every $v \in H^1_0(U)$ with $v \ge 0$ almost everywhere in $U$. Then

$$
\operatorname*{ess\,sup}_U u \le \sup_{\partial U} u^+.
$$

When $c \equiv 0$, the same bound holds without taking the positive part: $\operatorname*{ess\,sup}_U u \le \sup_{\partial U} u$. The proof tests with $v = (u - k)^+ \in H^1_0(U)$ extended by zero to $\mathbb{R}^n$ (requiring no boundary regularity on $\partial U$), bounds $\|Dv\|_{L^2(\Gamma_k)} \le (\|b\|_{L^\infty}/\theta)\|v\|_{L^2(\Gamma_k)}$ on $\Gamma_k = \{u > k,\ |Du| > 0\}$ (defined up to null sets), and absorbs the drift using the whole-space Sobolev inequality for $n \ge 3$ ($p = 2$, exponent $2^*$), the subcritical Sobolev inequality with $1 < q < 2$ for $n = 2$ (replacing $2^*$ by any finite exponent $> 2$), and $H^1_0(U) \hookrightarrow L^\infty(U)$ for $n = 1$, forcing $|\Gamma_k|$ to stay bounded below and giving a contradiction as $k \uparrow \operatorname*{ess\,sup}_U u$.

## Depends on

- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)
- [Sobolev space $H^1(U)$](../mem-h1-on.md)
- [Sobolev space $H^1_0(U)$](../mem-h10-on.md)

## Proof depends on

- [Gagliardo–Nirenberg–Sobolev inequality on Euclidean space](../../../../function-spaces/sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-inequality-rn.md)
- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)
- [Sobolev space $H^1_0(U)$](../mem-h10-on.md)

## Sources

- [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001](https://doi.org/10.1007/978-3-642-61798-0), Section 8.1, Theorem 8.1 (Weak maximum principle), pp. 179–180.
