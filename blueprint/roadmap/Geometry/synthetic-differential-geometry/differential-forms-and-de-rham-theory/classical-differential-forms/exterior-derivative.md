# The coboundary of forms on microcubes

Let $\mathcal E$ be a cartesian closed category with finite limits, $R$ a commutative ring object
satisfying the Kock–Lawvere axiom, $M$ an object, and $V$ an $R$-module satisfying the vector form of
the Kock–Lawvere axiom. For an $(n-1)$-form $\theta$ on $M$ with values in $V$, in the microcube sense,
its **coboundary** $d\theta$ is the unique $n$-form such that, for every infinitesimal singular
$n$-rectangle $\langle\gamma,d\rangle$,

$$
\int_{\partial\langle\gamma,d\rangle}\theta=\int_{\langle\gamma,d\rangle}d\theta .
$$

For an arbitrary $n$-current $\Gamma$ on $M$, its **boundary** is the $(n-1)$-current $\partial\Gamma$
given by $\int_{\partial\Gamma}\theta:=\int_\Gamma d\theta$. For a $0$-form, that is a map
$f:M\to V$, the $1$-form $df$ is the composite $M^D\xrightarrow{f^D}V^D\xrightarrow{\pi}V$, where
$\pi$ takes the principal part of a map $D\to V$.

## Depends on

- [Stokes' formula for infinitesimal rectangles defines the coboundary](../currents-and-stokes-theorem/stokes-for-infinitesimal-currents.md)
- [Differential forms on microcubes](microcube-forms.md)
- [Currents and infinitesimal rectangles](../currents-and-stokes-theorem/infinitesimal-current.md)
- [Modules satisfying the vector form of the Kock–Lawvere axiom](../../kock-lawvere-axiom/modules-satisfying-the-kock-lawvere-axiom/kock-lawvere-axiom-for-modules.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.14, Theorem 14.5 and (14.10), and (14.14) for $df$. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
