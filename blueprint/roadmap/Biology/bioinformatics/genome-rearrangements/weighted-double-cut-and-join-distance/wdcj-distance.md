# The wDCJ distance formula and its complexity

**The wDCJ distance formula and its complexity** (Fertin, Jean and Tannier 2017). Let
`g = (G, w₁)` and `h = (H, w₂)` be weighted genomes on the extremities of `N` genes
(`IsWeightedGenome`: perfect matchings with intergene sizes) that are evenly weighted,
`∑ e, w₁ e = ∑ e, w₂ e`. Write `c` for the number of cycles of their breakpoint graph `G ⊔ H`
(`numCycles`), `n_b` for the number of balanced ones (`balancedCycles`), `n_u` for the number of
unbalanced ones (`unbalancedCycles`), and `m` for `minMerges g h = n_u - p`, where `p` is the
largest number of parts of a partition of the unbalanced cycles into parts of total imbalance `0`
(`maxZeroSumParts`). A natural number `d` is the wDCJ distance when at most `d` wDCJs transform
`g` into `h` and no fewer do (`IsWDCJDistance`).

The statement takes the DCJ distance formula (`DCJDistanceWanted.dcj_distance`) as a hypothesis.
For genomes `A` and `B` on the same genes it provides a `d` with `2d = 2N - 2C - I` (`C` cycles
and `I` odd paths in the adjacency graph) such that at most `d` DCJs transform `A` into `B` and
no fewer do: the DCJ distance. Write `d_DCJ(G, H)` for the `d` it provides for `G` and `H`. Then:

1. if every cycle of `G ⊔ H` has imbalance `0`, then `d_DCJ(G, H)` is the wDCJ distance, and
   `d_DCJ(G, H) = N - c` and `d_DCJ(G, H) = N - n_b`;
2. there is `d` with `d = N - c + 2m` that is the wDCJ distance.

For the computational problem, inputs are pairs of weighted adjacency lists (`WDCJInput`), whose
weighted genomes are `firstGenome x` and `secondGenome x`, and `WellFormed x` says that both
lists describe weighted genomes and that these are evenly weighted. Then:

3. the decision problem that accepts the encodings of the instances `(x, K)` such that `x` is
   well formed and at most `K` wDCJs transform its first weighted genome into its second is
   NP-complete (`Cslib.Complexity.NPComplete`: in NP and NP-hard under polynomial-time many-one
   reductions), both with its numbers in binary (`wdcjDec`) and with its intergene sizes and `K`
   in unary (`wdcjUnaryDec`), so it is strongly NP-complete;
4. there is a polynomial-time computable `A` (`IsPolyTime`) such that for every well-formed input
   `x`, at most `A x` wDCJs transform the first weighted genome of `x` into the second, and
   `3 · A x ≤ 4k` for every `k` such that at most `k` wDCJs do: `A` approximates the wDCJ
   distance within a factor `4/3`;
5. the wDCJ distance is computed in fixed-parameter time in `n_u`: there is `R` computable in FPT
   time (`FPTTime`) such that, for every well-formed input `x`, `R` applied to the encoding of
   `x` and to the number `n_u` of unbalanced cycles of its weighted genomes is their wDCJ
   distance; and there is a polynomial-time computable `A` such that, for every well-formed input
   `x`, `A` applied to the encoding of `x` and to the list of `3^{n_u}` entries `true` is their
   wDCJ distance. The first part follows from the second, with `f k = 3^k`. The distance is thus
   computed in time polynomial in the input length and in `3^{n_u}`, that is in time
   `2^{O(n_u)} · poly(|x|)`: the base `3` of the source's bound `O*(3^{n_u})`, which counts the
   operations of a random-access machine, is not kept.

## Sources

- G. Fertin, G. Jean and E. Tannier, "Algorithms for computing the double cut and join distance on both gene order and intergenic sizes", Algorithms Mol. Biol. 12 (2017), 16, doi:10.1186/s13015-017-0107-y, Statement of the problem (`DCJ(g₁, g₂) = n - c`), Proposition 2, Theorems 7, 8, 11 and 12, and the discussion before Theorem 12 (`m = n_u - p`).
