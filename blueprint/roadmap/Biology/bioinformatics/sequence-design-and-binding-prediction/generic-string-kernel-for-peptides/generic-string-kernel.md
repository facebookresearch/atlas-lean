# Generic string kernel

For an encoding `ψ : α → ℝ^d` of the letters of an alphabet `α`,
a maximal substring length `L` and real numbers `σp, σc`, the generic string (GS) kernel of two
strings `x, x'` (lists over `α`) is
`GS(x, x') = ∑_{l=1}^{L} ∑_{i=0}^{|x|-l} ∑_{j=0}^{|x'|-l} e^{-(i-j)²/(2σp²)} e^{-D/(2σc²)}`,
`D = ‖ψ_l(x_{i+1..i+l}) - ψ_l(x'_{j+1..j+l})‖²`. Here `x_{i+1..i+l}` is the word of the `l`
letters of `x` from position `i` on, positions being counted from `0` (`i` runs over the
`|x| + 1 - l` starting positions, none when `|x| < l`), and `ψ_l(y) ∈ ℝ^{ld}` is the concatenation
of `ψ(y_1), …, ψ(y_l)`, whose coordinate `d k + p` is coordinate `p` of `ψ(y_{k+1})`. The
definition accepts all real `σp, σc`, with the convention `x / 0 = 0`.

## Sources

- S. Giguère, M. Marchand, F. Laviolette, A. Drouin and J. Corbeil, *Learning a peptide-protein binding affinity predictor with kernel ridge regression*, BMC Bioinformatics 14 (2013), 82, Eqs. (2)–(4).
