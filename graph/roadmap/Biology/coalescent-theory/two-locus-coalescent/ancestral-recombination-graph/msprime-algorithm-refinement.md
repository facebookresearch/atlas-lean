# msprime's segment representation of Hudson's algorithm

msprime implements Hudson's algorithm for the coalescent with recombination on explicit segments of ancestral material (Kelleher, Etheridge and McVean 2016, section "Efficient coalescent simulation"). A segment $(\ell, r, u)$ maps the half-open genomic interval $[\ell, r)$ to a tree node $u$; each ancestor is a set of non-overlapping segments, and the $n$ samples start as single segments $(0, m, u)$ over $m \ge 2$ loci. With $P$ the set of ancestors, recombination events occur at rate $\rho L/(m - 1)$, where $L$ is the number of available links (for each ancestor, the distance between the left end of its leftmost segment and the right end of its rightmost segment, minus one), and split one ancestor's segments at the chosen link; common ancestor events occur at rate $|P|(|P| - 1)$ in the paper's time units and merge two ancestors. Overlapping segments are first subdivided into their intersections and overhangs; each intersection becomes one coalescence record for a new node, while non-overlapping segments are carried over unchanged. The coalescence records are the output, from which the marginal trees are recovered. Baumdicker et al. (2022, section "Recombination") note that common ancestor events between ancestors with no overlapping segments can create ancestors carrying trapped material, in which further recombinations occur (segments that touch leave no gap), and cite $\rho(\rho + 1)(\sum_{i=1}^{n-1} 1/i)^2$ (their equation (1), taken from Hein et al. 2004) as an upper bound for the recombination events in trapped material, matching the observed quadratic growth of running time in $\rho$; Kelleher, Etheridge and McVean (2016, Fig. 2) observe this growth numerically, in contrast to the known upper bound $e^\rho$ for the recombination events in Hudson's algorithm. Both bounds are bounds in expectation, under the hypotheses of their sources. They do not hold for every run: with $n=2$, $m=4$ and $\rho>0$, any number of recombinations can occur with positive probability before all material has coalesced.

## Expansion

1. Prove output validity: in every completed run, the records covering each locus give nonconflicting parent assignments and a single rooted tree on the sampled leaves, with the same parent relationships and coalescence times as the genealogy built at that locus.
2. Derive the bound $\rho(\rho+1)(\sum_{i=1}^{n-1}1/i)^2$ for the expected number of recombinations in trapped material, cited as equation (1) of Baumdicker et al. from Hein et al., equation (5.10), with its hypotheses. Separately, establish a quadratic bound in $\rho$ on expected running time for fixed sample size under a specified cost model, accounting for other events and the work required to process events.

## Depends on

- [Ancestral segment state in Hudson’s algorithm](ancestral-segment-state.md)
- [Uniform-link recombination update](hudson-recombination-update.md)
- [Common-ancestor update of ancestral segments](common-ancestor-segment-update.md)

## Proof depends on

- [Locuswise readout of binary coalescence records](coalescence-record-readout.md)

## Sources

- J. Kelleher, A. M. Etheridge and G. McVean, Efficient coalescent simulation and genealogical analysis for large sample sizes, PLoS Comput. Biol. 12 (2016), e1004842, section "Efficient coalescent simulation", Introduction and Fig. 2. <https://doi.org/10.1371/journal.pcbi.1004842>
- F. Baumdicker et al., Efficient ancestry and mutation simulation with msprime 1.0, Genetics 220 (2022), iyab229, section "Recombination" and equation (1). <https://doi.org/10.1093/genetics/iyab229>
