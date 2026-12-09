# Admissible wrapping Hamiltonians, Reeb chords, and the exact action functional

Wrapped Floer theory equips a Liouville manifold with Hamiltonians of linear or quadratic radial growth on the cylindrical end, whose time-$1$ chords between conical Lagrangians correspond to interior intersections together with Reeb chords on the contact boundary, filtered by the exact action functional.

Let $(\widehat W, \widehat\lambda)$ be a Liouville manifold with contact boundary $(\partial W, \alpha)$ and radial coordinate $r \in [1, \infty)$ on the cylindrical end $[1, \infty) \times \partial W$.

1. **Linear and quadratic admissible Hamiltonians:** A smooth Hamiltonian $H : \widehat W \to \mathbb R$ is **linear of slope $w > 0$ at infinity** if $H(r, y) = w r + c$ for $r \ge r_0$ (with $w$ not the length of any Reeb chord of $\partial L_0, \partial L_1$ or closed Reeb orbit of $\alpha$); it is **quadratic at infinity** if $H(r, y) = r^2$ for $r \ge r_0$. Using the convention $\iota_{X_H} \widehat\omega = -dH$, on the cylindrical end $X_H(r, y) = H'(r) R_\alpha(y)$ is a positive radial multiple of the Reeb vector field $R_\alpha$.

2. **Hamiltonian chords and Reeb chords:** For two admissible exact Lagrangians $(L_0, f_0)$ and $(L_1, f_1)$, a **time-$1$ Hamiltonian chord** is a smooth path $x : [0, 1] \to \widehat W$ solving $\dot x(t) = X_H(x(t))$ with $x(0) \in L_0$ and $x(1) \in L_1$. On the cylindrical end $[r_0, \infty) \times \partial W$, each chord lies at a constant radial level $r$ and projects to a Reeb chord of $(\partial W, \alpha)$ from $\partial L_0$ to $\partial L_1$ of length $T = H'(r)$. For $H = r^2$, every Reeb chord of arbitrary length $T \ge 2r_0$ occurs uniquely at level $r = T/2$.

3. **Exact action functional:** Assuming nondegeneracy of all chords in $\mathcal X(L_0, L_1; H)$, the **exact symplectic action functional** on the path space $\mathcal P(L_0, L_1)$ is

$$
\mathcal A_H(x) = \int_0^1 \bigl(-x^*\widehat\lambda + H(x(t))\bigr)\,dt + f_1(x(1)) - f_0(x(0)).
$$

On the cylindrical end, where $f_i$ are constant and $x^*\widehat\lambda = r \alpha(H'(r) R_\alpha)\,dt = r H'(r)\,dt$, the action of a chord at level $r$ is $H(r) - r H'(r) + f_1 - f_0$ (which equals $-r^2 + f_1 - f_0 \to -\infty$ as $r \to \infty$ for $H = r^2$).

## Depends on

- [Liouville domains and symplectic completion](liouville-domain-and-symplectic-completion.md)
- [Exact, graded, and Spin Lagrangian branes](exact-graded-and-spin-lagrangian-branes.md)
- [Hamiltonian vector fields and the symplectic Poisson bracket](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-vector-field-and-symplectic-poisson-bracket.md)

## Proof depends on

- [Liouville domains and symplectic completion](liouville-domain-and-symplectic-completion.md)
- [Exact, graded, and Spin Lagrangian branes](exact-graded-and-spin-lagrangian-branes.md)
- [Hamiltonian vector fields and the symplectic Poisson bracket](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-vector-field-and-symplectic-poisson-bracket.md)

## Sources

- M. Abouzaid and P. Seidel, *An open string analogue of Viterbo functoriality*, Geom. Topol. 14 (2010), 627–718, §3.1, [doi:10.2140/gt.2010.14.627](https://doi.org/10.2140/gt.2010.14.627).
- M. Abouzaid, *A geometric criterion for generating the Fukaya category*, Publ. Math. Inst. Hautes Études Sci. 112 (2010), 191–240, §2, [doi:10.1007/s10240-010-0028-5](https://doi.org/10.1007/s10240-010-0028-5).
- A. F. Ritter, *Topological quantum field theory structure on symplectic cohomology*, J. Topol. 6 (2013), 391–489, §2, [doi:10.1112/jtopol/jts038](https://doi.org/10.1112/jtopol/jts038).
