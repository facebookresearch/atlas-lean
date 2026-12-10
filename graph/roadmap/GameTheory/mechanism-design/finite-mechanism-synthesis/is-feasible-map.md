# Is Feasible Map

The three rational checks for a zero-charge outcome map `a`:
1. At every report `r`, the selected outcome is allowed: `D.allow r (a r) = true`.
2. For every agent `i`, true profile `r` and unilateral false report `s`, its true-type value
   after misreporting is at most its truthful value:
   `D.value i (r i) (a (Function.update r i s)) ≤ D.value i (r i) (a r)`.
3. If `D.outside = some out`, then at every true profile and agent,
   `out i (r i) ≤ D.value i (r i) (a r)`; with `none` this clause is vacuous.
No prior weight is used in these checks, including at reports of weight zero.
