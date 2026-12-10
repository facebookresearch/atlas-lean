# String-centric characterization of maximal unitigs

Let `k ≥ 2` and `a ≥ 1`, let `R` be a
multiset of strings over a finite alphabet and `U` a finite set of strings, and let `K` be the set
of `k`-mers of `R` that occur at least `a` times (`KmerEvaluation.reliableKmers k R a`; all
`k`-mers of `R` when `a = 1`). Then `U` satisfies the conditions of Definition 1 without reverse
complements (`IsMaximalUnitigSet k a R U`) exactly when no unitig of the de Bruijn graph of `K` is
circular and `U` is the set of strings spelled by the unitigs of `K` (`CompactedDeBruijn.unitigs`).

This statement is derived here, not taken from the source. The source asserts that its
string-centric conditions describe exactly the maximal unitigs, without the clause that no unitig
is circular. That overlooks isolated cycles, cycles of nodes of in- and out-degree one: at the ends
of a string covering one, condition 3 fails, so then no set satisfies the conditions. The clause
corrects the source's claim.

## Sources

- A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods, Preliminaries (maximal unitigs and their string-centric definition, the claim corrected here) and Definition 1.
