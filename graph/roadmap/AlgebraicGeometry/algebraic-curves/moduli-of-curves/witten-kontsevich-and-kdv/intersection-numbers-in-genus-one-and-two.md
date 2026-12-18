# Explicit genus-$1$ and genus-$2$ descendant formulas from the string, dilaton, and KdV equations

In genus $1$, the free energy $F_1$ has the closed expression $F_1(\mathbf{t}) = -\frac{1}{24} \log(1 - I_1(u_0))$ in terms of the genus-$0$ series $u_0$, yielding closed formulas for all genus-$1$ correlators and explicit verification of the KdV flow at low genus-$2$ weights.

Define the genus-$0$ auxiliary series $I_k(u_0) := \sum_{j \ge 0} t_{j+k} \frac{u_0^j}{j!}$ for $k \ge 1$, so that differentiating the genus-$0$ string equation $u_0 = t_0 + \sum_{j \ge 1} t_j u_0^j / j!$ with respect to $t_0$ gives $\partial_{t_0} u_0 = (1 - I_1(u_0))^{-1}$. Then:

1. **Closed genus-$1$ free energy** (Witten 1991; Dijkgraaf–Witten 1990):

$$F_1(t_0, t_1, \dots) = \frac{1}{24} \log\!\left(\frac{\partial u_0}{\partial t_0}\right) = -\frac{1}{24} \log\bigl(1 - I_1(u_0)\bigr),$$

which gives $\langle \tau_1 \rangle_1 = \frac{1}{24}$ and, for every $n \ge 1$ and $d_1 + \dots + d_n = n$,

$$\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_1 = \frac{1}{24} \left( \frac{n!}{d_1! \cdots d_n!} - \sum_{k=2}^n (k - 2)! \, e_k(d_1, \dots, d_n) \frac{(n - k)!}{d_1! \cdots d_n!} \right)$$

(where $e_k$ is the $k$-th elementary symmetric polynomial, reducing to $\langle \tau_1^n \rangle_1 = \frac{(n-1)!}{24}$ when $d_i = 1$);
2. **Genus-$1$ and genus-$2$ KdV verification**: expanding $\partial_{t_1} u = u u_x + \frac{\hbar^2}{12} u_{xxx}$ at order $\hbar^2 t_3$ gives $\langle \tau_3 \tau_1 \tau_0^2 \rangle_1 = \langle \tau_3 \tau_0^2 \rangle_1 \langle \tau_0^3 \rangle_0 + \frac{1}{12} \langle \tau_3 \tau_0^5 \rangle_0 = \frac{1}{24} + \frac{1}{12} = \frac{1}{8}$, and at order $\hbar^4 t_6$ gives $\langle \tau_6 \tau_1 \tau_0^2 \rangle_2 = \langle \tau_6 \tau_0^2 \rangle_2 + \frac{1}{12} \langle \tau_6 \tau_0^5 \rangle_1 = \frac{1}{1152} + \frac{1}{288} = \frac{5}{1152}$.

## Depends on

- [Genus-$1$ evaluation $\langle \tau_1 \rangle_1 = 1/24$ and the generic $\mathbb{Z}/2$ stabilizer](genus-one-one-point-evaluation.md)
- [Dijkgraaf–Verlinde–Verlinde recursion and uniqueness of Virasoro solutions](dvv-recursion-from-virasoro-constraints.md)
- [The Witten–Kontsevich theorem](witten-kontsevich-theorem.md)
- [Genus-$1$ topological recursion relation for $\psi_1$](../tautological-ring/genus-one-topological-recursion-relation.md)

## Proof depends on

- [Genus-$1$ evaluation $\langle \tau_1 \rangle_1 = 1/24$ and the generic $\mathbb{Z}/2$ stabilizer](genus-one-one-point-evaluation.md)
- [Dijkgraaf–Verlinde–Verlinde recursion and uniqueness of Virasoro solutions](dvv-recursion-from-virasoro-constraints.md)
- [The Witten–Kontsevich theorem](witten-kontsevich-theorem.md)
- [Genus-$1$ topological recursion relation for $\psi_1$](../tautological-ring/genus-one-topological-recursion-relation.md)

## Sources

- R. Dijkgraaf and E. Witten, *Mean field theory, topological field theory, and multi-matrix models*, Nuclear Phys. B 342 (1990), §3, eq. (3.12), pp. 495–500, [https://doi.org/10.1016/0550-3213(90)90324-7](https://doi.org/10.1016/0550-3213(90)90324-7).
- E. Witten, *Two-dimensional gravity and intersection theory on moduli space*, Surveys in Differential Geometry 1 (1991), §2, pp. 253–258, [https://doi.org/10.4310/SDG.1990.v1.n1.a5](https://doi.org/10.4310/SDG.1990.v1.n1.a5).
- X. Liu, *Quantum product on the big phase space and the Virasoro conjecture*, Adv. Math. 169 (2002), §2, pp. 313–375, [https://doi.org/10.1006/aima.2001.2062](https://doi.org/10.1006/aima.2001.2062).
