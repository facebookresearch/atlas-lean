# Sign Certified equilibrium

For $f(x) = x + e^x - 2$, the recorded decision list $T, F, F, F, T, T, T, F, T, F$ is sign-certified from the bracket $[0, 1]$: with $m$ the midpoint of the current bracket, each true decision (keep the left half) has $f(m) \ge 0$ and each false decision (keep the right half) has $f(m) \le 0$. Each of the ten signs is checked by exact rational arithmetic on the six-term enclosure `expInterval q 6` of $e^q$.
