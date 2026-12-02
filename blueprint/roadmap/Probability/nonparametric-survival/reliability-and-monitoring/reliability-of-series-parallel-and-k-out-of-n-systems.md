# Reliability of series and parallel systems

Let $E$ be a finite set of components, possibly empty, whose lifetimes $T_e$ are mutually independent measurable real random
variables on one probability space, and let $t \ge 0$. A component is up at $t$ when $T_e > t$, so a component whose lifetime
equals $t$ is down at $t$. Let $T_{\mathrm{ser}}$ and $T_{\mathrm{par}}$ be the
[system lifetimes](../../not-yet-classified/part-14/system-lifetime/system-lifetime.md) of the
[series event](../../not-yet-classified/part-14/system-lifetime/series-event.md), in which every component is up, and of the
[parallel event](../../not-yet-classified/part-14/system-lifetime/parallel-event.md), in which at least one component is up,
computed from the lifetimes read in $[0, \infty]$ (a negative lifetime as $0$). Then

$$P(T_{\mathrm{ser}} > t) = \prod_{e \in E} P(T_e > t) \qquad\text{and}\qquad P(T_{\mathrm{par}} > t) = 1 - \prod_{e \in E} \bigl(1 - P(T_e > t)\bigr).$$

## Remarks

- The series lifetime is the minimum, and the parallel lifetime the maximum, of the lifetimes read in $[0, \infty]$
  ([series](../../not-yet-classified/part-14/system-lifetime/system-lifetime-series.md),
  [parallel](../../not-yet-classified/part-14/system-lifetime/system-lifetime-parallel.md)), that is $\infty$ and $0$ for
  an empty system ([series](../../not-yet-classified/part-14/system-lifetime/system-lifetime-series-empty.md),
  [parallel](../../not-yet-classified/part-14/system-lifetime/system-lifetime-parallel-empty.md)), so the series system is
  up at $t$ exactly when every component is, and the parallel system exactly when some component is
  ([up configurations](../../not-yet-classified/part-14/system-lifetime/lt-system-lifetime-iff.md)).

## Sources

- NIST/SEMATECH, *e-Handbook of Statistical Methods*, Section 8.1.8.2 (Series model), Section 8.1.8.2, <https://www.itl.nist.gov/div898/handbook/apr/section1/apr182.htm>. The source states a special case or part of the statement.
- NIST/SEMATECH, *e-Handbook of Statistical Methods*, Section 8.1.8.3 (Parallel or redundant model), Section 8.1.8.3, <https://www.itl.nist.gov/div898/handbook/apr/section1/apr183.htm>. The source states a special case or part of the statement.
