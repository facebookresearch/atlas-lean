# Translation bound for the Nevanlinna characteristic

Let $E$ be a complex normed space. For a meromorphic map $f:\mathbb C\to E$, a shift $a\in E$ and any real radius parameter $r$, the pole characteristics of $f$ and $f-a$ satisfy $|T_f(\infty,r)-T_{f-a}(\infty,r)|\leq \log^+\|a\|+\log 2$, where $\log^+t=\max(0,\log t)$ with value zero at zero. Here $T_f(\infty,r)$ is the Nevanlinna characteristic at the pole target (proximity plus logarithmic pole counting); $f-a$ means $z\mapsto f(z)-a$.

## Idea

Subtracting a constant does not change the poles. Only the proximity term needs to pay for the shift, so the error does not increase with the radius.

## Statements

- [A uniform bound under a change of origin](a-uniform-bound-under-a-change-of-origin.md) (`ValueDistribution.abs_characteristic_sub_characteristic_shift_le`)
