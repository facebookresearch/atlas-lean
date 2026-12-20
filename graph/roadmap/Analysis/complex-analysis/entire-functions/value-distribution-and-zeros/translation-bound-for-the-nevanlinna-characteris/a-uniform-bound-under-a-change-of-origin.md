# A uniform bound under a change of origin

Let $E$ be a complex normed space. For a meromorphic map $f:\mathbb C\to E$, a shift $a\in E$ and any real radius parameter $r$, the pole characteristics of $f$ and $f-a$ satisfy $|T_f(\infty,r)-T_{f-a}(\infty,r)|\leq \log^+\|a\|+\log 2$, where $\log^+t=\max(0,\log t)$ with value zero at zero. Here $T_f(\infty,r)$ is the Nevanlinna characteristic at the pole target (proximity plus logarithmic pole counting); $f-a$ means $z\mapsto f(z)-a$.

Source: Mathlib, [`ValueDistribution.abs_characteristic_sub_characteristic_shift_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/ValueDistribution/FirstMainTheorem.lean#L131 "ValueDistribution.abs_characteristic_sub_characteristic_shift_le").
