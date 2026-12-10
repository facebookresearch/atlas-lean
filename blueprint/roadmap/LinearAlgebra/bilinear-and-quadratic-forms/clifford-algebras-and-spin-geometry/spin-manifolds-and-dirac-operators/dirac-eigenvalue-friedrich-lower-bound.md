# Friedrich's lower bound for Dirac eigenvalues

On a closed Riemannian spin manifold of dimension $n \ge 2$ with scalar curvature bounded below by $R_0 > 0$, every eigenvalue $\lambda$ of the spin Dirac operator satisfies $\lambda^2 \ge \frac{n}{4(n - 1)} R_0$, with equality attained if and only if the eigenspinor is a real Killing spinor on an Einstein manifold.

Let $(M, g)$ be a compact, connected, oriented $n$-dimensional Riemannian spin manifold without boundary ($n \ge 2$), and let $R_0 = \min_{x \in M} R_{\mathrm{scal}}(x)$ denote the minimum of its scalar curvature.

**Theorem (Friedrich, 1980).**

1. **Sharp spectral lower bound:** For every real eigenvalue $\lambda$ of the spin Dirac operator $D$ (i.e. $D\psi = \lambda\psi$ for a nonzero smooth spinor $\psi \in \Gamma^\infty(M, \Sigma M)$),

$$
\lambda^2 \ge \frac{n}{4(n - 1)}\, R_0.
$$

(This refines the direct Lichnerowicz bound $\lambda^2 \ge \frac{1}{4} R_0$ by applying the Schrödinger–Lichnerowicz formula to $D$ and computing $\|\widetilde{\nabla}\psi\|^2$ for the modified connection $\widetilde{\nabla}_X \psi = \nabla^\Sigma_X \psi + \frac{\lambda}{n} X \cdot \psi$.)

2. **Equality characterization (Killing spinors):** When $R_0 > 0$, equality $\lambda^2 = \frac{n}{4(n - 1)} R_0$ holds for a nonzero eigenspinor $\psi$ if and only if $\psi$ is a **real Killing spinor** with Killing constant $\mu = -\lambda / n$:

$$
\nabla^\Sigma_X \psi = -\frac{\lambda}{n}\, X \cdot \psi \qquad \text{for all } X \in TM,
$$

in which case $(M, g)$ is necessarily an **Einstein manifold** with $\operatorname{Ric} = \frac{R_0}{n}\, g$ (in particular $R_{\mathrm{scal}} \equiv R_0$ is constant). On the unit round sphere $S^n$ ($R_{\mathrm{scal}} = n(n - 1)$), the bound gives $|\lambda| \ge \frac{n}{2}$, which is attained sharply by the canonical Killing spinors.

## Depends on

- [Atiyah–Singer spin Dirac operator and twisted Dirac operators](atiyah-singer-dirac-operator.md)
- [Scalar curvature](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/scalar-curvature.md)
- [Ricci curvature](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/ricci.md)

## Proof depends on

- [Schrödinger–Lichnerowicz formula for the spin Dirac operator](schrodinger-lichnerowicz-formula.md)
- [Curvature endomorphism and Ricci contraction of the spin connection](spin-connection-curvature-formula.md)
- [Principal symbol, ellipticity, and formal self-adjointness of the Dirac operator](dirac-operator-ellipticity-and-self-adjointness.md)

## Sources

- T. Friedrich, [*Der erste Eigenwert des Dirac-Operators einer kompakten, Riemannschen Mannigfaltigkeit nichtnegativer Skalarkrümmung*](https://doi.org/10.1002/mana.19800970111), Mathematische Nachrichten 97 (1980), 117–146.
- T. Friedrich, [*Dirac Operators in Riemannian Geometry*](https://doi.org/10.1090/gsm/025), Graduate Studies in Mathematics 25, AMS, 2000, Ch. 5.
