# Generic string kernel with general position and substring factors

For a maximal
substring length `L`, a function `A : ℝ → ℝ` and, for each `l`, a function `K l` on pairs of words
of length `l` over the alphabet `α`, the kernel of two strings `x, x'` (lists over `α`) is
`K(x, x') = ∑_{l=1}^{L} ∑_{i=0}^{|x|-l} ∑_{j=0}^{|x'|-l} A(i - j) K_l(x_{i+1..i+l}, x'_{j+1..j+l})`.
Here `x_{i+1..i+l}` is the word of the `l` letters of `x` from position `i` on, positions being
counted from `0`; `i` runs over the `|x| + 1 - l` starting positions, none when `|x| < l`.

## Sources

- S. Giguère, M. Marchand, F. Laviolette, A. Drouin and J. Corbeil, *Learning a peptide-protein binding affinity predictor with kernel ridge regression*, BMC Bioinformatics 14 (2013), 82, Theorem 1.
