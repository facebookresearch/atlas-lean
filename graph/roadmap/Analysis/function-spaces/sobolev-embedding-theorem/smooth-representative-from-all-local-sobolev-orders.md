# Smooth representative from all local Sobolev orders

Fix an open set $\Omega\subseteq\mathbb R^n$, $n\ge1$, and one exponent $1\le p<\infty$. Suppose that the real function class $u$ lies in $W^{k,p}_{\mathrm{loc}}(\Omega)$ for every positive integer $k$: on every relatively compact open subset, $u$ and its weak derivatives through order $k$ belong to $L^p$. Then there is a single $v\in C^\infty(\Omega)$ with $v=u$ Lebesgue-almost everywhere on $\Omega$.

For each multi-index $\alpha$, the classical derivative $\partial^\alpha v$ represents $D^\alpha u$. The smooth representative is unique: two continuous functions agreeing almost everywhere on an open set agree everywhere. No boundary regularity or differential equation is assumed.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Weak derivative of order `m` on a set](../sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Multi-indices of order at most `k`](../sobolev-classes-on-space-time-cylinders/multi-indices.md)

## Proof sketch

Write $f_\alpha=D^\alpha u$, including $f_0=u$. In the weak sense $D_j f_\alpha=f_{\alpha+e_j}$: test both sides against a compactly supported smooth function and commute its partial derivatives. Thus every $f_\alpha$ belongs to $W^{1,p}_{\mathrm{loc}}$. The following local argument spells out the exponent and representative steps in Remark 3.41.

For $n\ge2$, suppose all $f_\alpha$ belong to $L^r_{\mathrm{loc}}$, starting at $r=p$. If $r<n$, apply the first-order Sobolev inequality to each $f_\alpha$ on balls compactly contained in $\Omega$. All now belong to $L^{r^*}_{\mathrm{loc}}$, where $1/r^*=1/r-1/n$. Iterate: the reciprocal decreases by $1/n$ at each subcritical step, so a finite number of steps reaches or exceeds $n$ in the exponent. If the exponent equals $n$, use finite volume on each ball to **lower** it to $s=2n/3\ge1$ for the functions and their gradients; the subcritical gain at $s$ gives $s^*=2n>n$. In either case every $f_\alpha$ has first weak derivatives at the same finite exponent above $n$, hence a continuous representative on each interior ball.

For $n=1$, every $f_m$ is locally in $W^{1,1}$, including when $p=1$. On an interior interval, subtract the primitive $x\mapsto\int_{x_0}^x f_{m+1}(t)\,dt$ from $f_m$. The difference has zero weak derivative, hence is constant almost everywhere: it annihilates every smooth compactly supported test of integral zero, since such a test has a compactly supported primitive. Thus $f_m$ has an absolutely continuous version with increments given by the integral of $f_{m+1}$. The latter also has a continuous version, so the ordinary fundamental theorem identifies it everywhere with the classical derivative of the version of $f_m$.

To see the identification in higher dimensions, denote the continuous versions on a ball by $F_\alpha$. Local mollification commutes with weak differentiation. Both the mollifications of $F_\alpha$ and their coordinate derivatives therefore converge uniformly on smaller compact balls, respectively to $F_\alpha$ and $F_{\alpha+e_j}$, by uniform continuity there and on a compact neighborhood. Pass to the limit in the coordinate-segment integral formula for the mollifications. It gives $\partial_j F_\alpha=F_{\alpha+e_j}$, with continuous right-hand side. Iteration yields classical derivatives of every order for $F_0$. On overlapping balls the local versions coincide by continuity and almost-everywhere equality. A countable cover by interior balls thus gives one smooth function representing $u$ on $\Omega$.

## Proof depends on

- [Sobolev–Gagliardo–Nirenberg embedding on bounded C¹ domains](../sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-embedding-on-domains.md): use the subcritical first-order gain on interior balls.
- [Comparison of $L^p$ seminorms for $p \le q$](../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md): use finite volume only to lower the exponent at the critical step.
- [Sobolev embedding into continuous functions on bounded Lipschitz domains](../../numerical-analysis/higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/sobolev-embedding-into-continuous-functions-on-lipschitz-domains.md): apply the first-order case above the dimension to each weak derivative on a ball.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): recover the increments of the absolutely continuous interval representatives.
- [Local smooth approximation of Sobolev functions by mollification](../sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md): identify coordinate derivatives locally before gluing.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§3.5, Remark 3.41 and the first-order embedding summary, pp. 83–84](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=86); [§2.6, Remark 2.37(2), interval weak derivatives, p. 56](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=59).

## Related topics

- [Sobolev embedding theorem (Morrey regime)](sobolev-embedding.md)
