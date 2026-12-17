# Witten's free energy $F(t_0, t_1, \dots)$ and partition function $Z_{\mathrm{WK}}$

Witten's generating function $F(t_0, t_1, \dots; \hbar)$ assembles all $\psi$-class intersection numbers across all genera into a formal power series in infinitely many variables $(t_0, t_1, \dots)$ and genus parameter $\hbar$, with partition function $Z_{\mathrm{WK}} = \exp(F)$.

For each genus $g \ge 0$, define the genus-$g$ free energy $F_g \in \mathbb{Q}\llbracket t_0, t_1, t_2, \dots \rrbracket$ by

$$F_g(t_0, t_1, \dots) := \sum_{n \ge 1} \frac{1}{n!} \sum_{d_1, \dots, d_n \ge 0} \langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g \, t_{d_1} \cdots t_{d_n}.$$

Because $3g - 3 + n = \sum d_i$ has only finitely many solutions for each fixed monomial $t_0^{m_0} t_1^{m_1} \cdots$, each $F_g$ is a well-defined formal power series (e.g., $F_0 = \frac{t_0^3}{6} + \frac{t_0^3 t_1}{6} + \dots$, $F_1 = \frac{t_1}{24} + \frac{t_0 t_2}{24} + \frac{t_1^2}{48} + \dots$). The total **Witten free energy**, **partition function** ($\tau$-function), and **$2$-point function** $u$ are defined as

$$F(\mathbf{t}; \hbar) := \sum_{g \ge 0} \hbar^{2g - 2} F_g(\mathbf{t}), \qquad Z_{\mathrm{WK}}(\mathbf{t}; \hbar) := \exp\bigl(F(\mathbf{t}; \hbar)\bigr), \qquad u(\mathbf{t}; \hbar) := \hbar^2 \frac{\partial^2 F}{\partial t_0^2} = \sum_{g \ge 0} \hbar^{2g} \frac{\partial^2 F_g}{\partial t_0^2}.$$

Setting $\hbar = 1$ yields the standard ungraded formal series $F(t_0, t_1, \dots) = \sum_{g \ge 0} F_g(\mathbf{t})$ when working in the grading $\deg(t_k) = k - 1$ (where every nonzero term of $F_g$ has degree $3g - 3$).

## Depends on

- [Descendant $\psi$-class intersection numbers $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$](descendant-intersection-numbers.md)
- [Closed formula for genus-$0$ $\psi$-class intersection numbers](genus-zero-descendant-closed-formula.md)
- [Genus-$1$ evaluation $\langle \tau_1 \rangle_1 = 1/24$ and the generic $\mathbb{Z}/2$ stabilizer](genus-one-one-point-evaluation.md)

## Proof depends on

- [Descendant $\psi$-class intersection numbers $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$](descendant-intersection-numbers.md)
- [Closed formula for genus-$0$ $\psi$-class intersection numbers](genus-zero-descendant-closed-formula.md)
- [Genus-$1$ evaluation $\langle \tau_1 \rangle_1 = 1/24$ and the generic $\mathbb{Z}/2$ stabilizer](genus-one-one-point-evaluation.md)

## Sources

- E. Witten, *Two-dimensional gravity and intersection theory on moduli space*, Surveys in Differential Geometry 1 (1991), §2, eq. (2.17)–(2.19), pp. 248–251, [https://doi.org/10.4310/SDG.1990.v1.n1.a5](https://doi.org/10.4310/SDG.1990.v1.n1.a5).
- M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix Airy function*, Comm. Math. Phys. 147 (1992), §1.1, pp. 2–4, [https://doi.org/10.1007/BF02099526](https://doi.org/10.1007/BF02099526).
