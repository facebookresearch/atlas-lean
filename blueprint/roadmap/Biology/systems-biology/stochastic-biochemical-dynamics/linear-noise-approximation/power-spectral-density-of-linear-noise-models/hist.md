# Hist

The state after `k` steps of the descending recursion from the initial state at level `n`: level
`n − k` for `k ≤ n`, together with the coefficients `q_m` for `n − k < m ≤ n`. For `k ≥ n` the state
stays at level `0`, holding `q₁, …, qₙ`. Rawat and Martiniani (Phys. Rev. Research 6 (2024), 043179,
Theorem 1) define this only for a linear time-invariant system `dx = A x dt + L dW` at a stable
fixed point, with all eigenvalues of the Jacobian `A` of negative real part and `C = L D Lᵀ` for the
diagonal noise matrix `D`; the wanted theorem below writes `A = −J`. Here `J` and `C` are arbitrary
real `n × n` matrices.
