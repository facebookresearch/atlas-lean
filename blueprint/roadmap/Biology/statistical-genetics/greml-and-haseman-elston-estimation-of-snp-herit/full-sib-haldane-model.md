# Full-sib inheritance under Haldane's model

**Full-sib inheritance under Haldane's model** (Haldane 1919; Lander and Green 1987). Two
full siblings have non-inbred parents, and `l k` is the map length, in Morgans, of autosome `k`.
`vec k x ω` is the inheritance vector of the four meioses at position `x` of autosome `k`: its
entries `0` and `1` record which grandparental allele the father transmits to the first and to
the second sib, its entries `2` and `3` the same for the mother. The fields ask for joint
measurability in `(x, ω)` and for the two-locus laws of Haldane's model of crossing over at
positions `x ∈ [0, l k]` (no condition is imposed elsewhere, nor when `l k < 0`):

* at positions `x`, `y` of one autosome, the pair of inheritance vectors has the Lander–Green
  law `uniformPrior 4 * transition (haldane |x - y|) v w`: the vector at `x` is uniform, and
  each meiosis independently changes its grandparental origin between the two loci with
  probability `haldane |x - y| = (1 - exp (-2 * |x - y|)) / 2` (no interference);
* at positions of two different autosomes, the inheritance vectors are independent and uniform:
  `uniformPrior 4 * uniformPrior 4`.

These are the two-locus laws of the model in which crossovers form independent Poisson processes
of rate `1` per Morgan along each autosome in each meiosis; `haldaneSibModel` builds a process
with these laws from such Poisson processes.
