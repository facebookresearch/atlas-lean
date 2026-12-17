# Expected counts in the $R_{X/Y}$ statistic and their neutral expectation

1. For a finite set `s` of sites at which `nX i ≠ 0` chromosomes are sampled from `X` and
   `nY i ≠ 0` from `Y`, those of `X` carrying the derived allele forming `DX i` and those of `Y`
   forming `DY i`, `accumulationRatio s (#DX ·) nX (#DY ·) nY` is the ratio of
   `∑_{i ∈ s} #{(a, b) | a ∈ DX i, b ∉ DY i} / (nX i nY i)`, the expected number of sites at which
   a random chromosome from the sample of `X` carries the derived allele and a random chromosome
   from the sample of `Y` does not, to the converse.
2. For any frequencies `pX i`, `pY i` of the derived allele in `X` and `Y` at the sites `i ∈ s`,
   `∑ (pX i (1 - pY i) - pY i (1 - pX i)) = ∑ pX i - ∑ pY i`, the difference of the expected
   numbers of derived alleles per chromosome in `X` and in `Y`.
3. Let every site `i ∈ s` evolve neutrally under the two-population Wright–Fisher model `law`,
   with population sizes `MX t` and `MY t` (gene copies) in generation `t` after the split,
   `MX (t + 1) ≠ 0` and `MY (t + 1) ≠ 0`, fractions `mX t` of the parents of `X` drawn from `Y`
   and `mY t` of those of `Y` drawn from `X` (no parent from outside `X` and `Y`), and
   per-generation mutation probabilities `u i` (ancestral to derived) and `v i` (derived to
   ancestral) shared by `X` and `Y`, from a joint law `μ₀ i` of the counts at the split with total
   mass `1` and equal expected frequencies in `X` and `Y`; the frequencies in generation `T` are
   `pX i = a / MX T` and `pY i = b / MY T` for counts `(a, b)`, and the expected value of a sum
   over sites is the sum of the expected values at each site, whatever the linkage between sites.
   Then in every generation `T` the expected values of `∑ pX i` and `∑ pY i` are equal, whatever
   the population sizes; so are the expected values of `∑ pX i (1 - pY i)` and
   `∑ pY i (1 - pX i)`, and their ratio is `1` when they are nonzero.

(Do, Balick, Li, Adzhubei, Sunyaev and Reich, *Nature Genetics* 47 (2015) 126–131, main text
and Online Methods.)
