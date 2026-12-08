# Psd Denominator

The denominator `∑_{α≤n} q_α ω^{2α}` of the rational form of the power spectral density, where
`q_α` are the denominator coefficients of the descending recursion (`levq`). Rawat and Martiniani
(Phys. Rev. Research 6 (2024), 043179, Theorem 1) define this only for a linear time-invariant
system `dx = A x dt + L dW` at a stable fixed point, with all eigenvalues of the Jacobian `A` of
negative real part and `C = L D Lᵀ` for the diagonal noise matrix `D`; the wanted theorem below
writes `A = −J`. Here `J` and `C` are arbitrary real `n × n` matrices.
