# Psd Matrix

The power spectral density matrix at frequency `ω`, `S(ω) = (iωI + J)⁻¹ C (−iωI + J)⁻ᵀ`, where
the inverse of a singular matrix is taken to be `0`. Rawat and Martiniani (Phys. Rev. Research 6
(2024), 043179, Eqs. (1)–(3)) define `S(ω)` only for a linear time-invariant system
`dx = A x dt + L dW` at a stable fixed point, with all eigenvalues of the Jacobian `A` of negative
real part and `C = L D Lᵀ` for the diagonal noise matrix `D`; the wanted theorem below writes
`A = −J`. Here `J` and `C` are arbitrary real `n × n` matrices.
