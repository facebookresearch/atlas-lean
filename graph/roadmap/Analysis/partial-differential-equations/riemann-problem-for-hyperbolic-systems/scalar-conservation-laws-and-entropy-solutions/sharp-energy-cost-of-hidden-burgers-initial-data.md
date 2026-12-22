# Sharp energy cost of hidden Burgers initial data

Work with periodic Burgers **potentials**: for a real Lipschitz initial potential $F$ of period $P>0$, the observed potential at time $T>0$ is the quadratic Hopf–Lax value

$$V(x)=S_TF(x)=\min_{y\in\mathbb R}\left(F(y)+\frac{(x-y)^2}{2T}\right).$$

All potentials are lifted periodically to the line, with their additive constants fixed by the observed values. The velocity is the spatial derivative of the potential. Write $E(F)=\int_0^P |F'|^2$, **twice** its kinetic energy per period. We ask how much initial energy a change invisible at time $T$ costs, and what uncertainty remains under a known energy budget.

Let $V$ be a reachable Lipschitz snapshot, that is, $V=S_TF_0$ for some real Lipschitz $F_0$ of period $P$. Its least initial potential and its forced initial labels are

$$ B(y)=\max_{x\in\mathbb R}\left(V(x)-\frac{(x-y)^2}{2T}\right),\qquad K=\overline{\{x-TV'(x):V\text{ differentiable at }x\}}.$$

The gaps of $K$ (the connected components of $\mathbb R\setminus K$) are precisely $(x-TV'_-(x),x-TV'_+(x))$ at downward slope jumps $V'_+(x)<V'_-(x)$ of $V$, where $V'_-$ and $V'_+$ are the left and right derivatives. The ancestors of $V$, the real Lipschitz $F$ of period $P$ with $S_TF=V$, are exactly $F=B+h$ with $h$ periodic Lipschitz, $h\ge0$ and $h|_K=0$. **The slopes $B'$ and $V'$ have the same distribution** under uniform position over one period. Moreover every ancestor satisfies the exact identity

$$E(F)-E(V)=\int_0^P |h'|^2\,dy+\frac{2}{T}\int_0^P h\,dy.$$

Thus $B$ alone realizes the minimum initial energy, and the minimum is computable directly from the snapshot. No assumption that there are finitely many shocks is needed.

**Cost at a fixed label.** Fix $y$ in a lifted gap $(a,b)$ and require $F(y)=B(y)+q$, $q\ge0$. The smallest excess $E(F)-E(V)$ is

$$c_T(y-a,q)+c_T(b-y,q),\qquad c_T(\ell,q)=\begin{cases}
 2(2Tq)^{3/2}/(3T^2),&\ell\ge\sqrt{2Tq},\\
 q^2/\ell+q\ell/T-\ell^3/(12T^2),&0<\ell<\sqrt{2Tq}.
 \end{cases}$$

The unique minimizer has $h=0$ outside this gap modulo the period. On each side, of length $\ell$ equal to $y-a$ or $b-y$, use $z\in[0,\ell]$ measured from its gap endpoint **towards** $y$. For $q>0$ put $d=\min(\ell,\sqrt{2Tq})$, $v=(z-\ell+d)_+$. Then

$$h(z)=v^2/(2T)+(q/d-d/(2T))v.$$

The profile detaches from the zero obstacle inside the side if $\ell>\sqrt{2Tq}$; otherwise it is pinned at the endpoint. For $q=0$ use $h=0$ everywhere. At a forced label only height zero is possible. With an excess budget $e\ge0$ the range at a gap label is the entire interval from zero to the unique height whose cost is $e$.

**Sharp uniform uncertainty.** For the family $S_TF=V$, $E(F)\le E(V)+e$, take the supremum of $\|F_1-F_2\|_\infty$ over all pairs in the family. If $K$ has no gaps, or $e=0$, the diameter is zero. Otherwise let $l$ be **half the length of a longest gap**, and set $e_*=4l^3/(3T^2)$. The diameter is

$$q_* =\begin{cases}
 (3T^2e/4)^{2/3}/(2T),&0<e\le e_*,\\
 \sqrt{l^4/(3T^2)+le/2}-l^2/(2T),&e>e_*.
 \end{cases}$$

For $e\le e_*$ it can be attained at exactly the labels at least $\sqrt{2Tq_*}$ from **both** endpoints of their gap. For $e>e_*$ only midpoints of longest gaps attain it. At each such label the pair consisting of $B$ and the cost minimizer at height $q_*$ is extremal. The pointwise upper bounds need not come from one profile attaining them all at once.

## Depends on

- [The Hopf–Lax formula](../../viscosity-solutions-of-hamilton-jacobi-equations/hopf-lax-is-viscosity-solution.md)

## Proof depends on

- [Subdifferential of a convex function](../../../convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)
- [Lipschitz functions are the absolutely continuous functions with bounded derivative](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/lipschitz-functions/lipschitz-with-iff-absolutely-continuous.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Expansion

A good expansion links pages for:

- Equidistribution of the least ancestor’s slope with the terminal velocity.
- The fixed-label obstacle problem for the least energy excess and the sharp uniform uncertainty bound.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=361), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1, (12.1.6), printed pp. 351–352, for the conservation form, the setting of the Burgers velocity used here. The main result is derived here.
