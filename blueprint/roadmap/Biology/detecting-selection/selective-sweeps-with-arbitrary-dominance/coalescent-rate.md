# Rates of the structured coalescent

From `k = (k^b, k^w)` lineages in the beneficial
and the wild-type background, at beneficial-allele frequency `x` and recombination rate `ρ`,
the rate to `k'` is

* `C(k^b, 2) / x` for `k' = (k^b - 1, k^w)`;
* `C(k^w, 2) / (1 - x)` for `k' = (k^b, k^w - 1)`;
* `k^b ρ (1 - x)` for `k' = (k^b - 1, k^w + 1)`;
* `k^w ρ x` for `k' = (k^b + 1, k^w - 1)`;

and `0` for every other `k'`. A zero denominator gives the value `0`.

## Sources

- G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536, Definition 2.3.
