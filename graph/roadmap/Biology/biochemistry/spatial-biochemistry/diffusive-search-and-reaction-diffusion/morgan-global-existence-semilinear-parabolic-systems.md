# Morgan theorem: global existence for semilinear parabolic systems with an intermediate-sums Lyapunov structure

Semilinear parabolic systems that preserve nonnegativity have global, uniformly bounded solutions when their reaction terms satisfy an intermediate-sums condition and polynomial growth, which covers many chemical reaction networks.

Consider $u_t=D\Delta u+f(u)$ on a bounded smooth domain $\Omega\subset\mathbb R^n$ with homogeneous Neumann conditions, $u=(u_1,\dots,u_m)$, $D=\mathrm{diag}(d_1,\dots,d_m)$ with $d_i>0$, $f$ locally Lipschitz and quasi-positive, and bounded nonnegative initial data. Assume polynomial growth $|f(u)|\le K(1+|u|^{r})$ and the intermediate-sums condition: there is a lower triangular matrix $A=(a_{ij})$ with positive diagonal and $b>0$ such that $\sum_{j=1}^{i}a_{ij}f_j(u)\le b\bigl(1+\sum_{j=1}^{m}u_j\bigr)$ for $1\le i\le m$ and all $u\ge0$.

**Theorem (Morgan, 1989).** Under the hypotheses above, the solution exists globally, and it is uniformly bounded in time when the Lyapunov-type structure of the source holds (for instance, the full sum with $A$'s last row bounded by a linear function with negative slope):

$$
T_{\max}=\infty,\qquad \sup_{t\ge0}\|u(t)\|_{L^{\infty}(\Omega)}<\infty\ \ \text{under the Lyapunov structure}.
$$

The proof uses $L^p$ duality estimates and bootstrapping along the triangular structure; nonnegativity follows from quasi-positivity and the maximum principle.

## Depends on

None.

## Proof depends on

- [Weak maximum principle for second-order uniformly parabolic operators](../../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/weak-maximum-principle-for-parabolic-operators.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Semilinear parabolic systems, quasi-positivity and nonnegativity of solutions.
2. Intermediate-sums condition on the reaction terms.
3. $L^p$ estimates via duality and bootstrapping to $L^\infty$.
4. Global existence and uniform boundedness.

## Sources

- [J. Morgan, *Global existence for semilinear parabolic systems*, SIAM Journal on Mathematical Analysis 20(5) (1989), 1128-1144.](https://doi.org/10.1137/0520075)
