# Genotype classes and IBD relationship matrix of an autopolyploid full-sib family

Let
`m ≥ 2` be even, and let two parents of ploidy `m` with distinctly labelled copies each transmit
a set of `m / 2` of their `m` copies, chosen uniformly and independently, so that the genotype of
an offspring, the set of copies it receives, has law `genotypeLaw m`. Then:

1. a parent has `m.choose (m / 2)` gametes (sets of `m / 2` of its copies); under
   `genotypeLaw m`, the set `G.toLeft` of copies that an offspring receives from the first
   parent, and the set `G.toRight` it receives from the second, equal each gamete with
   probability `1 / m.choose (m / 2)` and every other set with probability `0`; there are
   `p = m.choose (m / 2) ^ 2` genotype classes, `genotypeLaw m` gives each of them probability
   `1 / p` and every other set of copies probability `0`, and `p = 36`, `400` and `4900` for
   `m = 4`, `6` and `8`;
2. the shared-copy matrix `Π = sharedCopyMatrix m`, with `Π j j' = |j ∩ j'| / m`, has
   `Π j j = 1`, every entry `Π j j'` equals `k / m` for a natural number `k ≤ m`, `Π` is positive
   semidefinite, and `Π j j' = (1_j ⬝ᵥ 1_j') / m` for the `0`–`1` indicators `1_j` of the copies
   in the genotype classes `j`;
3. for every real matrix `Z` indexed by individuals `i` and genotype classes `j`, the IBD
   relationship matrix `G = Z * Π * Zᵀ` (`ibdRelationshipMatrix Z`) has
   `G i i' = ∑ j, ∑ j', Z i j * Z i' j' * Π j j'` and is positive semidefinite; if the entries
   of `Z` are nonnegative and every row of `Z` sums to `1`, then every entry of `G` lies in
   `[0, 1]`, and `G i i = 1` exactly when `Z i j = 1` for some `j`; and for random genotypes `J`
   of `i` and `J'` of `i'` on a probability space, measurable and independent, with
   `P(J = j) = Z i j` and `P(J' = j) = Z i' j` for every `j`, the expected fraction
   `|J ∩ J'| / m` of the `m` copies of `i` that are IBD with copies of `i'` is `G i i'`.

The last clause needs `J` and `J'` independent, as the product `Z i j * Z i' j'` in the formula
for `G` presumes. At `i = i'` it is about two independent draws from row `Z i`, not about the
genotype of `i` paired with itself: every copy of `i` is IBD with a copy of `i`, a fraction `1`,
while for a row `Z i` of nonnegative entries summing to `1`, `G i i = 1` only when some
`Z i j = 1`.

da Silva Pereira et al. (2020), section "QTL mapping analyses" and its subsection "REMIM model and
hypothesis testing", count the gametes and the genotype classes, define `Π` and `G`, and give the
formula for the entries of `G` and their range `[0, 1]`.
