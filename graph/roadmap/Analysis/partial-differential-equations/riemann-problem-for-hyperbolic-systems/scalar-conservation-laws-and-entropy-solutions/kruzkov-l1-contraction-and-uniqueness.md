# Kružkov L¹ contraction, comparison principle and uniqueness theorem

Any two bounded Kružkov entropy solutions of a multidimensional scalar conservation law satisfy a local finite-speed $L^1$ contraction and order-preservation estimate, yielding uniqueness and $L^1$ stability.

Let $n \ge 1$, let $T > 0$, and let $F \in C^1(\mathbb{R}; \mathbb{R}^n)$. Suppose $u, v \in L^\infty(\mathbb{R}^n \times (0, T))$ are Kružkov entropy solutions of $\partial_t u + \operatorname{div}_x F(u) = 0$ with initial data $u_0, v_0 \in L^\infty(\mathbb{R}^n)$. Set $K = \max(\|u\|_{L^\infty}, \|v\|_{L^\infty})$ and $M = \sup_{|z| \le K} |F'(z)|$. Then for almost every $t \in (0, T)$ and every $R > 0$:

1. (**Local $L^1$ contraction**)

$$
\int_{|x| \le R} |u(x, t) - v(x, t)|\,dx \le \int_{|x| \le R + M t} |u_0(x) - v_0(x)|\,dx;
$$

2. (**Comparison principle**) if $u_0 \le v_0$ almost everywhere on $|x| \le R + M t$, then $u(\cdot, t) \le v(\cdot, t)$ almost everywhere on $|x| \le R$;
3. (**Global $L^1$ contraction and uniqueness**) if $u_0 - v_0 \in L^1(\mathbb{R}^n)$, then $\|u(\cdot, t) - v(\cdot, t)\|_{L^1(\mathbb{R}^n)} \le \|u_0 - v_0\|_{L^1(\mathbb{R}^n)}$; in particular, if $u_0 = v_0$ a.e., then $u = v$ a.e. on $\mathbb{R}^n \times (0, T)$.

The proof applies Kružkov's doubling-of-variables method: test the $u$-inequality at $(x, t)$ with $k = v(y, s)$ and the $v$-inequality at $(y, s)$ with $k = u(x, t)$ against a mollified diagonal test function $\Phi(x, t, y, s) = \psi(\frac{x+y}{2}, \frac{t+s}{2}) \delta_h(\frac{x-y}{2}) \delta_h(\frac{t-s}{2})$, sum, and let $h \to 0^+$.

## Depends on

- [Kružkov entropy solution of a multidimensional scalar conservation law](kruzkov-entropy-solution.md)

## Proof depends on

- [Kružkov entropy solution of a multidimensional scalar conservation law](kruzkov-entropy-solution.md)
- [Test function on an open set](../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Sources

- [S. N. Kružkov, First order quasilinear equations in several independent variables, *Math. USSR-Sb.* 10 (1970), 217–243](https://doi.org/10.1070/SM1970v010n02ABEH002156), Section 3, Theorem 1, pp. 224–230.
- [C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Springer, 2016](https://doi.org/10.1007/978-3-662-49451-6), Section 6.2, Theorem 6.2.2, pp. 153–157.
