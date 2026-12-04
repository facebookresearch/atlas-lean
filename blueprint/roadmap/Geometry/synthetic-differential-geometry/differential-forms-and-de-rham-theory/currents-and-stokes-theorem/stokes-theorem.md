# Stokes' theorem for rectangle currents

Let $\mathcal E$ be a topos and $R$ a commutative ring object satisfying the Kock–Lawvere axiom, with
a preorder $\leq$ compatible with its ring structure satisfying the integration axiom, with
$\mathcal E$ stably cartesian closed.
For $a_1\leq b_1,\dots,a_n\leq b_n$, the geometric boundary of the rectangle current
$\Gamma=[a_1,b_1]\times\dots\times[a_n,b_n]$ agrees with its boundary as a current:

$$
\int_{\partial_{\mathrm{geom}}\Gamma}\theta=\int_\Gamma d\theta
$$

for every $R$-valued $(n-1)$-form $\theta$ on microcubes in $|[a_1,b_1]|\times\dots\times|[a_n,b_n]|$.

## Depends on

- [Rectangle currents and their geometric boundary](rectangle-currents.md)
- [The boundary of a current](boundary-of-a-current.md)
- [The coboundary of forms on microcubes](../classical-differential-forms/exterior-derivative.md)
- [The integration axiom](../../synthetic-calculus-and-integration/the-integration-axiom/integration-axiom.md)
- [Primitives on closed intervals](../../synthetic-calculus-and-integration/the-integration-axiom/primitives-on-closed-intervals.md)

## Proof depends on

- [Rules for integrals](../../synthetic-calculus-and-integration/the-integration-axiom/rules-for-integrals.md)
- [The fundamental theorem of calculus](../../synthetic-calculus-and-integration/the-integration-axiom/fundamental-theorem-of-calculus.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.15, Theorem 15.1 (Stokes; the proof is given for $n=2$), with (15.3). [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
