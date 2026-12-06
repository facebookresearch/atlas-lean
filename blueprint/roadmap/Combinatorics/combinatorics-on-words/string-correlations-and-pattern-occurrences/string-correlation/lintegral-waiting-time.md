# Expected waiting time

**Expected waiting time** (Guibas–Odlyzko, in Odlyzko 1985): for i.i.d. letters over an
alphabet of `q = |α| ≥ 2` letters with the discrete measurable structure, each letter having
probability `1 / q` under the probability measure `ν`, and a nonempty word `A`, the expected
waiting time until `A` first appears is `F(q) = q AA_q = ∑_r q^r`, summed over the lengths
`1 ≤ r ≤ |A|` for which the length-`r` suffix of `A` equals its length-`r` prefix (`r = |A|`
included).

## Remarks

Odlyzko's version, for a fair coin: "the expected number of coin tosses until A appears is $\sum_{n=0}^\infty f(n)2^{-n} = F(2)$, and by (4.2) this is $2AA_2$" (Section 5.1), with $AA_t$ the autocorrelation of $A$ read "as a polynomial in the variable $t$, with the most significant bits being the ones on the left" (Section 3).

## Sources

- Odlyzko (1985), presenting Guibas and Odlyzko (1981); for every alphabet size, Peres (2009), Section 1.1.
