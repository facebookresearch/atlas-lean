# Zero-edge Dirichlet data in a sector

In polar coordinates $(x,y)=(r\cos\theta,r\sin\theta)$, a sector with opening $0<\alpha\le2\pi$ has $0<\theta<\alpha$. Fix $a>0$. The radial interval is chosen by an optional outer radius $b$ and an interior or exterior choice: without $b$ it is $0<r<a$ (interior) or $a<r<\infty$ (exterior); with $b$ it is $a<r<b$, which requires $b>a$, and the exterior choice together with $b$ never holds. Given $g:\mathbb R^2\to\mathbb R$, the functions $u$ and $g$ form zero-edge Dirichlet data when $u$ is [harmonic](../../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md) on the sector (twice continuously differentiable there, with vanishing Laplacian), tends to $0$ at each point of the two open radial edges $\theta=0,\alpha$, and tends to $g(p)$ at each point $p$ of the open circular arc $r=a$ and, in the annular case, of the arc $r=b$. When $\alpha=2\pi$ the edges are the two sides of a cut.

The boundary values are limits from within the sector at points on the open arcs and edges.

## Remarks

The source's claims beyond the statement above. The source writes Laplace's equation in polar coordinates as $u_{rr}+r^{-1}u_r+r^{-2}u_{\theta\theta}=0$ and poses the problem first in the sector $r<a$ (Ivrii, 2021, (6.3.3), p. 219; (6.5.10)–(6.5.12), p. 232). Separating variables, it expands a solution in angular sine modes with radial powers, keeping only the growing powers for $r<a$, only the decaying ones for $r>a$, and both for $a<r<b$; see [Separated harmonic expansion on a sector](separated-harmonic-expansion-on-a-sector.md) (Ivrii, 2021, (6.5.13)–(6.5.14), pp. 232–233). It treats a half-annulus and a cut disk by this method (Ivrii, 2021, Examples 6.5.1–6.5.2, pp. 233–234).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=242), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.3.1, (6.3.3), p. 219; §6.5.2, (6.5.10)–(6.5.12) and the three radial intervals following (6.5.14), pp. 232–233; cut disk in Example 6.5.2, p. 234.
