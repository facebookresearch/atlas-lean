# Primal–dual approximation schema for covering linear programs

For a nonnegative covering integer program, any integral primal feasible solution and dual feasible solution satisfying $\alpha$-approximate primal complementary slackness and $\beta$-approximate dual complementary slackness guarantee an $\alpha \beta$-approximation to the integer optimum.

Let $A \in \mathbb{R}_{\ge 0}^{m \times n}$, $b \in \mathbb{R}_{\ge 0}^m$, and $c \in \mathbb{R}_{\ge 0}^n$, and consider the primal covering LP $\min \{ c^\top x : A x \ge b,\; x \ge 0 \}$ and its dual packing LP $\max \{ b^\top y : A^\top y \le c,\; y \ge 0 \}$. Let $\alpha \ge 1$ and $\beta \ge 1$, and suppose $x \in \mathbb{Z}_{\ge 0}^n$ is primal feasible and $y \in \mathbb{R}_{\ge 0}^m$ is dual feasible satisfying:

1. (**$\alpha$-approximate primal complementary slackness**) For every $j \in \{1, \dots, n\}$, if $x_j > 0$ then

$$
\frac{c_j}{\alpha} \le (A^\top y)_j \le c_j.
$$

2. (**$\beta$-approximate dual complementary slackness**) For every $i \in \{1, \dots, m\}$, if $y_i > 0$ then

$$
b_i \le (A x)_i \le \beta \, b_i.
$$

Then

$$
c^\top x \le \alpha \beta \, b^\top y \le \alpha \beta \, \mathrm{OPT}_{\mathrm{LP}} \le \alpha \beta \, \mathrm{OPT}_{\mathrm{IP}},
$$

where $\mathrm{OPT}_{\mathrm{LP}}$ and $\mathrm{OPT}_{\mathrm{IP}}$ are the infima of $c^\top z$ over the vectors $z\in\mathbb R^n_{\ge0}$, respectively $z\in\mathbb Z^n_{\ge0}$, with $Az\ge b$. The dimensions $m$ and $n$ may be zero.

## Expansion

Statement prerequisites:

- [Weak duality for linear programs](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/weak-linear-programming-duality.md)

Proof prerequisites:

- [Weak duality for linear programs](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/weak-linear-programming-duality.md)

## Sources

- M. X. Goemans and D. P. Williamson, "A general approximation technique for constrained forest problems", *SIAM Journal on Computing* 24(2) (1995), 296–317, <https://doi.org/10.1137/S0097539793242618>
- V. V. Vazirani, *Approximation Algorithms*, Springer, 2001, Ch. 15 (§15.1), <https://doi.org/10.1007/978-3-662-04565-7>
- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, §7.1, pp. 161–164, <https://doi.org/10.1017/CBO9780511921735>
