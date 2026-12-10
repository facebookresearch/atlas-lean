# Copy-number threshold for rescue by plasmid heterozygosity

**Copy-number threshold for rescue by plasmid heterozygosity** (Dewan and Uecker 2025,
Theorems 1 and 2 and Eq. (6)). Cells carry `n ≥ 1` plasmid copies; a cell with `i` mutant copies
divides at rate `1 + s_i` and dies at rate `1`, under the dominant fitness function with
`-1 < s_min < 0 < s_max` (`s_i = s_min` for `i ∈ {0, n}` and `s_max` otherwise), and its plasmids
are replicated by scheme `r` (regular or random) and split uniformly into two daughters of `n`
copies each. Lineages are followed in discrete generations: a type-`i` cell divides before dying
with probability `ρ_i = (1 + s_i) / (2 + s_i)` (`divisionProb`), and `Q_i` is the extinction
probability of the lineage of one type-`i` cell (`extinctionProbability`). Let `s*` be
`threshold n r`: `2 / (2n - 3)` for regular and `4n / (2n² - 3n - 1)` for random replication.
Then:

1. for every heterozygous type `0 < i < n`, the lineage of one type-`i` cell has positive
   probability of establishment, `1 - Q_i > 0`, iff `s_max > s*`;
2. the establishment probability `P_est` of a new mutation (`establishmentProb`: `1 - Q_1` under
   regular replication, Eq. (5) under random replication) is positive iff `n ≥ 2` and
   `s_max > s*`;
3. for a homozygous wild-type population of initial size `N0 > 0` and a per-copy mutation rate
   `u > 0`, the rescue probability `rescueProb u n N0 s_min P_est` is
   `1 - exp (-u n N0 (1 + s_min) / |s_min| P_est)`, and it is positive iff `n ≥ 2` and
   `s_max > s*`;
4. the thresholds are `2` (regular) and `8` (random) at `n = 2`, decrease strictly in `n ≥ 2`,
   and tend to `0` as `n → ∞`;
5. under random replication and for `n ≥ 2`, in the long run all heterozygous types are equally
   abundant: for heterozygous types `i` and `j`, the share
   `E_i[Z_k(j)] / ∑_{0 < l < n} E_i[Z_k(l)]` of type `j` among the mean numbers of heterozygous
   cells in generation `k` of the lineage of one type-`i` cell tends to `1 / (n - 1)`.
