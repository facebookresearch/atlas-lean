# Inverted Dirichlet limit of lineage-count ratios in the Yule establishment approximation, and its preservation in the deterministic phase

For finitely many loci with positive mutation parameters `Θ i = 2 * Nₑ * μ i`,
the Yule establishment approximation, initialized with no immortal lineages,
has joint ratio limit given by independent gamma ratios and the displayed
inverted Dirichlet density. The reference count tends to infinity almost surely;
convergence holds both by event number and at its successive reference-count
hitting times. The event chain and limit law are independent of positive selection
strength. This is an unbounded approximation, not a limit of counts in a fixed
finite population.

The biological interpretation is a panmictic haploid population with forward
mutation only, complete redundancy of derived alleles and fitness `s_b * Z`.
Haldane's small-selection approximation is formalized by
`MathlibExt.Biology.PopulationGenetics.Haldane.tendsto_survivalProb_div`;
`MathlibExt.Biology.PopulationGenetics.Ewens.hoppeLaw` supplies the related
partition-valued urn background. Neither is assumed to provide a finite-colour
Dirichlet limit or an exact finite-selection establishment probability.

During the deterministic phase, the linkage-equilibrium ODE preserves the ratios
and their law on any closed observation interval where the reference frequency
is nonzero. The conclusion is conditional on this ODE, without an assertion
about arbitrary linkage.

## Sources

- I. Höllinger, P. S. Pennings and J. Hermisson, "Polygenic adaptation: From sweeps to subtle frequency shifts", PLoS Genetics 15 (2019), e1008035, Methods, Equations (1), (3)–(7), https://doi.org/10.1371/journal.pgen.1008035.
