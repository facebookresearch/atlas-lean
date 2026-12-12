# Steady-state frequencies of the regeneration process

For real rates $w$, $u$, $v$,
`steadyState w u v` is the sequence $(x_i)_{i \ge 0}$ with $x_0 = \frac{v}{v + w}$ and,
for $i \ge 1$, $x_i = \frac{w}{u} \cdot \frac{v}{v + w} \cdot \left(\frac{u}{v + u}\right)^i$,
with a quotient by $0$ read as $0$.

## Sources

- introduced here, for the steady-state frequencies of A. H. Knoll and M. A. Nowak, *The timetable of evolution*, Sci. Adv. 3 (2017) e1603076 (Fig. 3, legend: "x₀ = v/(v + w) and xᵢ = (w/u)(v/(v + w))(u/(v + u))ⁱ"), which are stated there as the frequencies of the wild type and of the intermediate steps at steady state, assuming neutrality.
