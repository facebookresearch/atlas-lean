# ML-KEM decompression of a coefficient vector

For nonzero `q` and natural width `d`,
decode each entry of the length-`n` vector of residues modulo `2^d`. Return the class modulo
`X^n + 1` of the polynomial with these coefficients in ascending degree order. At `n = 0` this
uses the empty sum. See FIPS 203, §2.4.4 and §4.2.1, Eq. (4.8).
