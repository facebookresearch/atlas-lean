# Prigogine–Lefever Brusselator Hopf Limit-Cycle Theorem

The Brusselator's unique equilibrium is stable below $B = 1+A^2$ and unstable above it, where a supercritical Hopf bifurcation creates a stable limit cycle, and a periodic orbit exists for every $B > 1+A^2$.

The Brusselator network $A \to X$, $B + X \to Y + D$, $2X + Y \to 3X$, $X \to E$, with $A$ and $B$ held at constant concentration, has dimensionless mass-action kinetics

$$
x' = A - (B+1)x + x^2y, \qquad y' = Bx - x^2y,
$$

for $x,y \ge 0$, with constants $A>0$ and $B>0$.

(i) Equilibrium. The unique equilibrium in $[0,\infty)^2$ is $(A, B/A)$; its Jacobian has trace $B - 1 - A^2$ and determinant $A^2>0$.

(ii) Stability. The equilibrium is asymptotically stable if $B<1+A^2$ and a repeller if $B>1+A^2$. At $B = 1+A^2$ the eigenvalues are $\pm iA$, they cross the imaginary axis with speed $\tfrac12$ in $B$, and the first Lyapunov coefficient is negative, so a supercritical Hopf bifurcation occurs: for $0 < B - (1+A^2)$ small there is an orbitally asymptotically stable periodic orbit of amplitude of order $\sqrt{B-1-A^2}$ and period close to $2\pi/A$.

(iii) Periodic orbit. For every $B>1+A^2$ there is a compact positively invariant region in $(0,\infty)\times[0,\infty)$, bounded by the $x$-axis, the vertical line $x=\delta$ with $0<\delta<A/(B+1)$, a horizontal segment at height $Y>B/\delta$, a segment of slope $-1$ lying in $\{x>A\}$, and a vertical segment close to the $x$-intercept of that line, that contains the equilibrium; since the equilibrium is a repeller, the Poincaré–Bendixson theorem yields at least one nonconstant periodic orbit in the open positive quadrant surrounding it.

## Context

The Brusselator was introduced to show that a chemically plausible mechanism, far from equilibrium, can produce sustained oscillations and symmetry-breaking patterns, a cornerstone of the thermodynamics of dissipative structures. Its explicit threshold $B = 1+A^2$ makes it the standard textbook chemical oscillator.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (i) and the stability claims follow by direct computation of the Jacobian $\begin{pmatrix} B-1 & A^2 \\ -B & -A^2 \end{pmatrix}$. The Hopf statement needs the transversality derivative $\tfrac12$ of the real part of the eigenvalues in $B$ and an explicit normal-form computation of the first Lyapunov coefficient, which is negative. Existence of a periodic orbit for $B>1+A^2$ follows from a trapping region bounded by the $x$-axis, the vertical line $x=\delta$ with $0<\delta<A/(B+1)$, a horizontal segment at height $Y>B/\delta$, a segment of slope $-1$ lying in $\{x>A\}$, and a vertical segment close to the $x$-intercept of that line, using $(x+y)' = A - x$, together with Poincaré–Bendixson. Prerequisites are the planar Poincaré–Bendixson theorem, the Hopf bifurcation theorem with first Lyapunov coefficient, and construction of the positively invariant trapping polygon.

## Sources

- [I. Prigogine and R. Lefever, Symmetry breaking instabilities in dissipative systems. II, J. Chem. Phys. 48 (1968) 1695–1700](https://doi.org/10.1063/1.1668896)
