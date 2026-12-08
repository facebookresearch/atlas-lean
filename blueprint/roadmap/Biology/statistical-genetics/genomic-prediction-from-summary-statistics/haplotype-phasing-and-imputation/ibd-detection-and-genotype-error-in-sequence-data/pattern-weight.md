# Pattern Weight

`ε ^ j * (1 - ε) ^ (4 - j)`: the probability of one specified pattern of `j` allele errors among
the four observed alleles of a pair, each allele miscalled independently with probability `ε` (no
binomial coefficient). The exponent `4 - j` is natural-number subtraction, so for `j > 4` the value
is `ε ^ j`.
