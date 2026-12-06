# Qubit Pauli operators as qudit Pauli operators

For `q = 2` the qudit operators
`X(x) Z(z)` (`quditPauli 2`) are the qubit Pauli operators up to phase: every element
`i ^ k X^x Z^z` of the Pauli group `Cslib.CodingTheory.PauliGroup n` has matrix `i ^ k` times
`X(x) Z(z)`.

## Sources

- A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070v2, Section II, the definitions of `X(a)` and `Z(b)`.
