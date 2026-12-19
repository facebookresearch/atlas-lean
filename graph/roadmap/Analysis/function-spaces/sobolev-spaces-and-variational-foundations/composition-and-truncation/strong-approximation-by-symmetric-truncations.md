# Strong approximation by symmetric truncations

Let $\Omega\subseteq\mathbb R^n$ be open and $1\le p<\infty$. For real $u\in W^{1,p}(\Omega)$ and $\lambda>0$, clip the values of $u$ to the interval $[-\lambda,\lambda]$:

$$
T_\lambda u=\max(-\lambda,\min(u,\lambda)).
$$

Then $T_\lambda u\in W^{1,p}(\Omega)$ and $\|T_\lambda u-u\|_{W^{1,p}(\Omega)}\to0$ as $\lambda\to\infty$. Thus bounded Sobolev functions approximate $u$ in the full first-order norm, not just in $L^p$.

For a one-sided cutoff at $c\in\mathbb R$, the assertion is local: $\min(u,c)\in W^{1,p}_{\rm loc}(\Omega)$, meaning Sobolev membership on every open set compactly contained in $\Omega$. Its gradient equals $\nabla u$ on $\{u<c\}$ and zero on $\{u\ge c\}$, almost everywhere. For $\max(u,c)$ the corresponding sets are $\{u>c\}$ and $\{u\le c\}$.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): use real functions with first weak derivatives in $L^p$ on the given open set.
- [Weak partial derivative on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md): the gradient consists of the weak first partial derivatives.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): gradient identities disregard Lebesgue-null exceptional sets.
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../sobolev-classes-on-space-time-cylinders/sobolev-norm.md): strong approximation controls the function and each first weak derivative in $L^p$.

## Proof depends on

- [Weak gradients of minima and maxima](weak-gradients-of-minima-and-maxima.md): restrict to relatively compact open subsets before taking minima and maxima with constants; the clipped function has magnitude at most $|u|$ and its weak gradient has magnitude at most $|\nabla u|$ globally.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the value and gradient errors tend to zero almost everywhere; their $p$-powers have integrable majorants proportional to $|u|^p$ and $|\nabla u|^p$, respectively.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=34), Department of Mathematics, Aalto University, 2026, §2.2, Remarks 2.4(4), printed pp. 31–32, including the final dominated-convergence estimate.
