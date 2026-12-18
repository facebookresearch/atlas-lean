# Family Euler Characteristic Of Quotient eq

For a finite family `a : I → R` over a Noetherian commutative ring `R`, assume
`R / Ideal.span (Set.range a)` has finite composition length over `R`. Its Euler
invariant, computed with chosen cutoff `|I| + 1`, equals the alternating sum of
`length_R(H_j(K(a)))` for `0 ≤ j ≤ |I|`. Finiteness of these homology lengths is supplied by
`familyHomology_length_ne_top_of_quotient`; this equality only unfolds the invariant.
