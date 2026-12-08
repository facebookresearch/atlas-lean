# Ancestral selection graph of a sample

For a sample of `n ≥ 1` individuals, scaled selection coefficient `σ ≥ 0`, scaled mutation
rate `ϑ ≥ 0`, and mutation probabilities `ν` summing to one, there is a backward graphical
law, independent of types, for the random graph of their potential ancestral lines. It starts
with one line per sampled individual; while `k` lines are active, each line branches at rate
`σ` into its incoming and continuing branches, each unordered pair coalesces at rate `1`,
and each line receives mutation marks to types `0` and `1` at rates `ϑ * ν 0` and `ϑ * ν 1`
without changing the lines, all through independent competing clocks. Backward times are
strictly increasing with finitely many events in every bounded interval. Once frozen (a
single line with `σ = ϑ = 0`), idle filler events continue at rate `1` so streams stay total;
they carry no graph information. Here `σ` is the scaled selection coefficient of the limiting
diffusion, whose selective drift is `σ * x * (1 - x)` in the frequency `x` of the beneficial
type `0`, and time is in the units in which a pair of lines coalesces at rate `1`; backward
time is measured from the sampling moment. The joint law of each finite prefix of event kinds
and holding times is the product of the normalized jump probabilities with independent
exponential holding-time laws, which is the competing-clock construction above.

## Sources

- E. Baake and A. Wakolbinger, "Lines of descent under selection", J. Stat. Phys. 172 (2018), 156–174, https://doi.org/10.1007/s10955-017-1921-9, Section 3; section numbering as in arXiv:1710.08209v1, pp. 7–8. The graph is due to S. M. Krone and C. Neuhauser, "Ancestral processes with selection", Theoret. Population Biol. 51 (1997), 210–237, https://doi.org/10.1006/tpbi.1997.1299. See also R. Durrett, "Probability Models for DNA Sequence Evolution", 2nd ed., Springer (2008), https://doi.org/10.1007/978-0-387-78168-6, §6.1.4, pp. 199–200.
