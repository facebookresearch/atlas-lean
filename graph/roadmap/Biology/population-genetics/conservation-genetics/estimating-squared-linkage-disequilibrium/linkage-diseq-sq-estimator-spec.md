# Multinomial form, subset and ordering counts, ordered-draw probabilities and sign of the haplotype-count estimator of `D²`

**Multinomial form, subset and ordering counts, ordered-draw probabilities and sign of the
haplotype-count estimator of `D²`.** Write `AB = (true, true)`, `Ab = (true, false)`,
`aB = (false, true)` and `ab = (false, false)`, and let `k₁`, `k₂` and `k₃` be the haplotype
compositions `(2, 0, 0, 2)`, `(0, 2, 2, 0)` and `(1, 1, 1, 1)` in the order `AB, Ab, aB, ab`: two
`AB` and two `ab`, two `Ab` and two `aB`, and one of each. Write `C(4; k)` for the multinomial
coefficient `Nat.multinomial univ k`.

1. For all haplotype counts `c` with `n = ∑ g, c g`,
`D²̂ = C(n_AB, 2) C(n_ab, 2) / (C(4; k₁) C(n, 4)) + C(n_Ab, 2) C(n_aB, 2) / (C(4; k₂) C(n, 4)) -
2 n_AB n_Ab n_aB n_ab / (C(4; k₃) C(n, 4))`; for `n < 4` both sides are `0`.
2. The multinomial coefficients are `C(4; k₁) = 6`, `C(4; k₂) = 6` and `C(4; k₃) = 24`.
3. For every sample `s : Fin n → Bool × Bool` of `n` haplotypes, with counts
`n_g = #{i | s i = g}`, the numbers of four-element subsets of the sample with compositions `k₁`,
`k₂` and `k₃` are `C(n_AB, 2) C(n_ab, 2)`, `C(n_Ab, 2) C(n_aB, 2)` and `n_AB n_Ab n_aB n_ab`.
4. For `k` each of `k₁`, `k₂` and `k₃`, the orderings of the composition `k`, the sequences
`w : Fin 4 → Bool × Bool` in which each haplotype `g` occurs exactly `k g` times, number `C(4; k)`.
5. For haplotype frequencies `f` that are the point masses `μ.real {g}` of a probability measure
`μ` on haplotypes, so that `f` lies on the probability simplex, the probabilities `P(w)` that four
independent draws from `μ` show, in order, the haplotypes `w = (AB, AB, ab, ab)`,
`(Ab, Ab, aB, aB)` and `(AB, Ab, aB, ab)` are `f_AB² f_ab²`, `f_Ab² f_aB²` and
`f_AB f_Ab f_aB f_ab`, and the linkage disequilibrium `D = f_AB f_ab - f_Ab f_aB` (`linkageDiseq f`)
satisfies `D² = P(AB, AB, ab, ab) + P(Ab, Ab, aB, aB) - 2 P(AB, Ab, aB, ab)`.
6. For every `n ≥ 4`, the estimator is negative at some counts with total `n`, such as
`(n_AB, n_Ab, n_aB, n_ab) = (1, 1, 1, n - 3)`; hence for every `n ≥ 4` and every real function `e`
of the counts, such as an estimate of `D`, `D²̂ ≠ e²` at some counts with total `n`: the estimator
is not the square of an estimate of `D`.

(Ragsdale and Gravel, *Mol. Biol. Evol.* 37 (2020): Materials and Methods, "Estimating Statistics
from Phased Data", gives the estimator in the form of item 1, with multinomial factors that
account for the number of distinct orderings, and reads each term of the expansion of `D²` as the
probability of an ordered configuration of four sampled haplotypes, citing Strobeck and Morgan,
*Genetics* 88 (1978), 829–844, and Hudson, *Genetics* 109 (1985), 611–631, for that reading;
Discussion, "Tradeoffs and Limitations", notes that the estimator can take values outside the
expected range of `D²`, which item 6 makes precise.)
