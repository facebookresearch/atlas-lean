# Decomposition program

For a flow network `N`, a list `S` of walk variables satisfies
the decomposition program with `k` walks when `S.length = k`; every `q ∈ S` satisfies
`IsReachILP N.E N.s N.t q.x q.d q.y` and `1 ≤ q.w`, together with `q.x e ≤ 1` for every `e` when
`binary = true`; and `∑_{q ∈ S} q.w * q.x e = N.f e` for every edge `e ∈ N.E`. The flow
equations multiply the decision variables `q.w` and `q.x`, so the program is a nonlinear integer
program.

## Sources

- Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Sections 2.3 and 3.3.
