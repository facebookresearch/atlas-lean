# Rectangle currents and their geometric boundary

Let $\mathcal E$ be a topos and $R$ a commutative ring object satisfying the Kock–Lawvere axiom, with
a preorder $\leq$ compatible with its ring structure satisfying the integration axiom, with
$\mathcal E$ stably cartesian closed.
For $a_1\leq b_1,\dots,a_n\leq b_n$ put $U=|[a_1,b_1]|\times\dots\times|[a_n,b_n]|\subseteq R^n$. An
$R$-valued $n$-form $\omega$ on microcubes in $U$ determines $f:U\to R$ by

$$
\omega\bigl((d_1,\dots,d_n)\mapsto(x_1+d_1,\dots,x_n+d_n)\bigr)=f(x_1,\dots,x_n),
$$

and the **rectangle current** $[a_1,b_1]\times\dots\times[a_n,b_n]$ on $U$ is

$$
\int_{[a_1,b_1]\times\dots\times[a_n,b_n]}\omega:=\int_{a_n}^{b_n}\cdots\int_{a_1}^{b_1}f(x_1,\dots,x_n)\,dx_1\cdots dx_n .
$$

For $i=1,\dots,n$ and $\alpha\in\{0,1\}$ its $(i,\alpha)$ **face** is the push-forward of the
$(n-1)$-dimensional rectangle current obtained by omitting $[a_i,b_i]$, along the map inserting $a_i$
(for $\alpha=0$) or $b_i$ (for $\alpha=1$) as $i$th coordinate. Its **geometric boundary** is the sum
of its $2n$ faces with the signs $(-1)^{i+\alpha}$.

## Depends on

- [Currents](currents.md)
- [Differential forms on microcubes](../classical-differential-forms/microcube-forms.md)
- [Closed intervals of the line](../../synthetic-calculus-and-integration/the-integration-axiom/closed-interval.md)
- [Primitives on closed intervals](../../synthetic-calculus-and-integration/the-integration-axiom/primitives-on-closed-intervals.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.15, (15.1)–(15.2), and the faces and the geometric boundary of the current (15.2). [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
