# NP with polynomial advice

The class NP/poly consists of the decision problems `L` for
which there are polynomials `p` and `q` with natural-number coefficients, bitstrings
`a₀, a₁, a₂, …` with `|aₙ| ≤ p(n)` for every `n`, and a polynomial-time computable function `R`
from pairs of a pair of bitstrings and a bitstring to booleans, such that for every bitstring `x`,
`L(x)` is true if and only if `R((x, a_{|x|}), w)` is true for some bitstring `w` with
`|w| ≤ q(|x|)`.

## Sources

- R. M. Karp and R. J. Lipton, *Some connections between nonuniform and uniform complexity classes*, Proc. 12th ACM Symposium on Theory of Computing (1980), 302–309 (advice classes).
