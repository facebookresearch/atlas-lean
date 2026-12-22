# Effective closure of D-finite series under sum, product, derivative, and integral

Over a field $K$ of characteristic $0$, D-finite formal power series form a differential subalgebra of $K[[x]]$ closed under formal integration, with explicit order bounds $r_1 + r_2$ for sums and $r_1 r_2$ for Cauchy products.

Let $K$ be a field of characteristic $0$ and let $f, g \in K[[x]]$ be D-finite formal power series of orders $r_1$ and $r_2$ respectively (meaning $\dim_{K(x)} V_f = r_1$ and $\dim_{K(x)} V_g = r_2$, where $V_h = \operatorname{span}_{K(x)}\{h^{(m)} : m \ge 0\} \subseteq K((x))$). Then:

1. **Addition:** $f + g$ is D-finite of order at most $r_1 + r_2$, since $V_{f + g} \subseteq V_f + V_g$.
2. **Cauchy product:** The power-series product $f \cdot g$ is D-finite of order at most $r_1 r_2$, because by the iterated Leibniz rule every derivative $(f g)^{(m)} = \sum_{j=0}^{m} \binom{m}{j} f^{(j)} g^{(m - j)}$ lies in the $K(x)$-span of the $r_1 r_2$ products $\{f^{(a)} g^{(b)} : 0 \le a < r_1,\, 0 \le b < r_2\}$.
3. **Formal differentiation:** $f' = D_x f$ is D-finite of order at most $r_1$, since $V_{f'} \subseteq V_f$.
4. **Formal indefinite integration:** For any constant $c \in K$, the formal integral $F(x) = c + \sum_{n \ge 0} \frac{[x^n] f}{n + 1} x^{n + 1}$ satisfies $D_x F = f$ and is D-finite of order at most $r_1 + 1$ (since $V_F \subseteq K(x) \cdot F + V_f$, and any annihilator $L$ of $f$ yields $L \circ D_x$ annihilating $F$).

In each case, expressing the first $R + 1$ derivatives (for the corresponding order bound $R$) in the finite-dimensional spanning set and solving a homogeneous linear system over $K(x)$ computes an explicit annihilating differential operator.

## Depends on

- [D-finite formal power series](d-finite-formal-power-series.md)

## Proof depends on

- [D-finite formal power series](d-finite-formal-power-series.md)
- [Leibniz rule for iterated derivations](../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/iterated-leibniz-rule/iterate-mul.md)
- [Differentiating a formal integral](../../../RingTheory/formal-power-series/formal-differential-equations-and-cole-hopf-series/formal-causal-differential-equations/pderiv-p-integral.md)

## Sources

- R. P. Stanley, "Differentiably finite power series," *European J. Combin.* 1 (1980), 175–188 (Theorem 2.3), <https://doi.org/10.1016/S0195-6698(80)80051-5>.
- R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999), Theorem 6.4.9 (§6.4), <https://doi.org/10.1017/CBO9780511609589>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 7 (§7.3), <https://doi.org/10.1007/978-3-7091-0445-3>.
