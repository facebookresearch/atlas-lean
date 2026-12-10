# The function `G` of one buyer on an interval without a top

For `0 ≤ r < s` with no top of
the buyer in `[r, s)`, `cdfOn r` is continuous on `[r, s]`, agrees with the ordinary CDF `P(V ≤ x)`
for `x ∈ (r, s)`, and agrees with the strict lower tail `P(V < x)` at both ends `x = r` and `x = s`
(`cdfOn_spec`). It is `1` for a finite-top buyer whose top is below `r`, `t / (t + θ.r)` for a
triangular buyer whose top is at least `s`, `0` for a point mass at or above `s`, and `t / (t + 1)`
for `TRI(∞)`.

At the right end it can differ from the CDF: for a point mass at `s` it is `0 = P(V < s)` while
`P(V ≤ s) = 1`, because a bid equal to the reserve `s` qualifies. Outside `[r, s]`, or when a top
lies in `[r, s)`, it need not agree with either.
