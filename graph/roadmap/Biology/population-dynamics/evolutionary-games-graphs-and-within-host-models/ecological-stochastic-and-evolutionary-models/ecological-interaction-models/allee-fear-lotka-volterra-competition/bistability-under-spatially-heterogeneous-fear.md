# Absence of Turing patterns in the Allee–fear Lotka–Volterra competition model

**Model.** On a bounded domain $\Omega \subset \mathbb{R}^n$ with Neumann boundary conditions, consider the reaction–diffusion version of the Allee–fear Lotka–Volterra competition system

$$u_t = d_1 \Delta u + u\Big[(1-u)(u-p)\frac{1}{1+q(x)v} - a v\Big],\qquad v_t = d_2 \Delta v + b\,v\,(1 - v - c u),$$

with $0 < p < 1$, $a, b, c > 0$, flat positive initial data, and a fear function $q \in C^1(\Omega)$, $q \ge 0$, vanishing at most on a set of measure zero. Write $\hat{q} = \min_\Omega q$ and $\tilde{q} = \max_\Omega q$, and for a constant $\mathbf{q}$ let $A_1 = ac^2\mathbf{q} + 1$, $A_2 = -(2ac\mathbf{q} + ac + p + 1)$, $A_3 = a + a\mathbf{q} + p$ and $\Delta(\mathbf{q}) = A_2^2 - 4A_1A_3$.

**Theorem (no Turing patterns for constant fear).** Let $q(x) \equiv q > 0$ be constant, and let $E_* = (u_*, v_*)$, $u_*, v_* > 0$, be an interior equilibrium of the kinetic system ($d_1 = d_2 = 0$) that is linearly stable, i.e. its reaction Jacobian $J$ has $\operatorname{tr}J < 0$ and $\det J > 0$. Then $E_*$ admits no diffusion-driven (Turing) instability: for all $d_1, d_2 > 0$ and every eigenvalue $\lambda_k \ge 0$ of $-\Delta$ with Neumann boundary conditions on $\Omega$, both eigenvalues of $J - \lambda_k\operatorname{diag}(d_1, d_2)$ have negative real part, i.e. no Fourier mode is linearly unstable.

## Depends on

- [Linearly unstable Fourier mode](../../../../../pattern-formation/turing-instability-and-diffusion-driven-patterns/turing-patterns-and-diffusion-driven-instability/is-unstable-mode.md)
- [Equilibria and bifurcations of the Lotka–Volterra competition model with Allee and fear effects](equilibria-and-bifurcations-of-the-allee-fear-competition-model.md)

## Proof depends on

- [Mode instability iff the dispersion polynomial is negative](../../../../../pattern-formation/turing-instability-and-diffusion-driven-patterns/turing-patterns-and-diffusion-driven-instability/is-unstable-mode-iff-dispersion-det-neg.md)

## Expansion

**Remark (bistability for heterogeneous fear, derived here, not stated by the source in this form).** Suppose that $1 < c \le 1/\mathbf{q} + 1$, $0 < p < 1/c$, $\Delta(\mathbf{q}) > 0$ and $2A_1 + A_2 > 0$ for both $\mathbf{q} = \hat{q}$ and $\mathbf{q} = \tilde{q}$. Then both competitive outcomes occur:

- every flat initial datum $(u_0, v_0)$ with $u_0, v_0 > 0$ close enough to $(1,0)$ gives a solution that converges uniformly to $(1,0)$;
- every flat initial datum with $0 < u_0 < p$ and $v_0 > 0$ gives a solution that converges uniformly to $(0,1)$.

The following argument supports this remark.

Since $v \le \max\{1, v_0\}$ by comparison with the logistic equation, the fear factor $1/(1+q(x)v)$ stays between two positive constants. At $(1,0)$ the reaction Jacobian is upper triangular and independent of $x$, because $v = 0$ there: its diagonal entries are $-(1-p)$ and $b(1-c)$, both negative when $c > 1$. With Neumann conditions the linearized operator has eigenvalues $-(1-p) - d_1\lambda_k$ and $b(1-c) - d_2\lambda_k$, $\lambda_k \ge 0$ the Neumann eigenvalues of $-\Delta$, so $(1,0)$ is exponentially stable and nearby data converge to it. If $0 < u_0 < p$, then on $\{0 \le u \le u_0\}$ the growth rate of $u$ is at most $-(1-u_0)(p-u_0)/(1 + \tilde{q}\max\{1, v_0\}) < 0$, so comparison gives $u \le u_0 e^{-\delta t}$ for some $\delta > 0$, and then $v \to 1$ from the logistic equation for $v$ with a vanishing perturbation. Only $c > 1$ enters these two arguments; the remaining hypotheses place each constant-fear kinetic system in the source's strong-competition regime, with an interior saddle $E_{1*}$ whose stable manifold separates the two basins. For constant fear the linearization at an interior equilibrium has $B_2, B_3, B_4 < 0$ and positive determinant, which forces $B_1 < 0$ and violates the necessary Turing condition.

**Differences from the source.** The source's PDE results rest on its Theorem 6.7, which prints the pointwise comparison $\tilde u \le \widetilde u \le u \le \widehat u \le \overline u$ between the heterogeneous-fear system and constant-fear systems with $\mathbf q = \tilde q$ and $\mathbf q = \hat q$. That comparison fails where $u < p$: there the Allee factor $(1-u)(u-p)$ is negative, so a larger fear factor lowers the growth of $u$ there while it raises it where $u > p$, and no pointwise order between the systems follows. This page therefore states neither Theorem 6.7 nor the results proved from it in the form the source prints; its statement is only the constant-fear Theorem 6.13, whose proof does not use Theorem 6.7.

- *Exclusion (not stated).* Theorem 6.8 prints that if "$(2ac\mathbf q + ac + p + 1)^2 < 4(ac^2\mathbf q + 1)(a + a\mathbf q + p)$ for $\mathbf q = \hat q, \tilde q$, then the solution $(u,v)$ … converges uniformly to the spatially homogeneous state $(0,1)$ as $t \to \infty$ for any choice of flat initial data", and Corollary 6.9 prints the same conclusion "for initial data $(u_0(x), v_0(x)) \in L^\infty(\Omega)$". Both are false: for $a = 0.1$, $p = 0.5$, $c = 5$, $b = 1$ and $q \equiv 1$ the hypothesis holds ($9 < 9.8$, so $\Delta(1) = -0.8$), yet $(1,0)$ is exponentially stable by the computation above, and flat data such as $(0.99, 0.01)$ and $(0.6, 0.3)$ converge to $(1,0)$ (with constant $q$ flat data stay flat, so this is the kinetic system, integrated numerically), as the source's own Theorem 4.1 ($E_1$ is a stable node when $c > 1$) predicts. Any correct version needs at least $c < 1$.
- *Bistability (corrected).* Theorem 6.10 prints, under "$1 \le c \le \frac{1}{\mathbf q} + 1$", that "there exists sufficiently small initial data $[u_0(x), v_0(x)]$ such that the solution $(u,v)$ converges uniformly to the spatially homogeneous state $(1,0)$", and "sufficiently large intial [sic] data $[u_1(x), v_1(x)]$" for which it converges to $(0,1)$; its proof chooses the data in a wedge at the interior saddle between the separatrices of the two constant-fear systems and applies Theorem 6.7. The remark above differs from it in three ways. Small data go the other way: if $\sup u_0 < p$ the solution converges to $(0,1)$, as shown above, so the data reaching $(1,0)$ are those near $(1,0)$. Both existence claims are justified by the local stability of $(1,0)$ and the comparison for $u_0 < p$ instead of the wedge construction, which rests on Theorem 6.7. And the case $c = 1$ is left out, because there the eigenvalue $b(1-c)$ at $(1,0)$ vanishes and linearized stability decides nothing.

## Sources

- Shangming Chen, Fengde Chen, Vaibhava Srivastava and Rana D. Parshad, "Dynamical analysis of a Lotka–Volterra competition model with both Allee and fear effects", International Journal of Biomathematics 17 (2023), 2350077, <https://doi.org/10.1142/s1793524523500778>; numbering as in arXiv:2303.04919: Theorem 6.13 (the statement), with Theorem 6.10 behind the Expansion remark (Theorems 6.7 and 6.8 and Corollary 6.9 are discussed above but not stated), with Theorem 4.1 for the stability of $E_1$.
