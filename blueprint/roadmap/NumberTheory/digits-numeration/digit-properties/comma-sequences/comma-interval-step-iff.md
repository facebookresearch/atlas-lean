# Comma interval steps by reachability and the cutoff

A step `commaIntervalStep b d u k v`
holds iff `0 < v ≤ b²`, the comma sequence from `d b^k - u` reaches `top - v` (possibly in zero
steps), and every comma successor of `top - v` is at least `top`. Here `top = (d + 1) b^k`
if `d < b - 1`, and `top = b^(k + 1)` otherwise. Subtraction is in `ℕ`. The successor
condition holds vacuously in the terminal case.
