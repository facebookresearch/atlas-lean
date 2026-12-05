# Distribution uniformity of congruence-derivative matrices for tandem repeat detection

Let `s : Fin n → Fin 4` be a DNA sequence of length `n`, with the nucleotides numbered `0 = A`,
`1 = C`, `2 = G`, `3 = T`, and let `p` be a candidate period. Positions and columns are numbered
from `0`: position `k : Fin n` is the source's position `k + 1` and column `j : Fin p` its column
`j + 1`. Position `k + 1` falls in column `j + 1` when `k + 1 ≡ j + 1 (mod p)`, that is, when
`k % p = j`, as in the source's text and Fig. 1; read literally, its Eq. (1), `mod(k, p) = j` for
`j = 1, …, p`, would leave column `p` empty.

* The **congruence-derivative (CD) matrix** `cdMatrix s p` is the `4 × p` matrix whose entry
  `f_{α,j} = cdMatrix s p α j` is the number of positions `k` with `s k = α` and `k % p = j`.
* The **distribution uniformity** of `s` at period `p` is
  `DU(p) = ∑_α ∑_j (f_{α,j} - n / (4p))²`.
* Its **normalized form** is `NDU(p) = DU(p) / n` (`normalized`), the **copy number** is
  `CP(p) = n / p` (`copyNumber`), and the **perfect level** is
  `PR(p) = (∑_j max_α f_{α,j}) / n` (`perfectLevel`).
* A word `d : Fin p → Fin 4` is a **consensus repeat unit** (`IsConsensus`) when each letter `d j`
  is a most frequent nucleotide of column `j`: `f_{α,j} ≤ f_{d j, j}` for every `α`.

Divisions follow Lean's convention `x / 0 = 0`, which matters only when `n = 0` or `p = 0`; the
source takes `n ≥ 1` and `p ≥ 1`.

## Sources

- C. Yin, "Identification of repeats in DNA sequences using nucleotide distribution uniformity", arXiv:1608.00567 (2016), Section 2, Definitions 2.1–2.6; published in J. Theor. Biol. 412 (2017) 138–145, doi:10.1016/j.jtbi.2016.10.013, cited here with the arXiv version's numbering.
