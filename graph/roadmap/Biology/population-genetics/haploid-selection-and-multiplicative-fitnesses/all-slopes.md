# All slope functions of interacting trajectories

For the births
$(t_1, a_1), \ldots, (t_n, a_n)$, run the residency computation, then, for the trajectories
$0, \ldots, n$ in order of birth: move a pointer forward, from where it was, as long as the next
residency starts at or before the trajectory's birth time, one unit per move; then walk the
residencies from there, one unit per visited residency. With $L$ the trajectory's half-line, on the
residency of the half-line $P$, from the time $u$ (the birth time, then the start of the residency),
record the breakpoint $(u, b_L - b_P)$; if $b_L - b_P < 0$ and the time $d$ at which $L - P + 1$
reaches $0$ comes before the start of the next residency, or there is none, record $(d, 0)$ and
stop; otherwise go on to the next residency, if there is one. The $i$-th list holds the breakpoints
of the trajectory $i$. Nothing else is counted.

## Sources

- introduced here, for the $O(kn)$ computation of the slope functions of Friedl, Nemkin and Tóbiás (Random Structures & Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Corollary 3.4; numbering of arXiv:2502.11561v4 (the version read)), which is stated there as the existence of such an algorithm.
