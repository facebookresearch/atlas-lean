# Desc Step

One step of the descending recursion, from level `m ≥ 1` to level `m − 1`:
`P'_{m-1} = J P_m − P_m Jᵀ − J P'_m Jᵀ`, then the coefficient `q_m`, which is `1` for `m = n`,
`(n − m)⁻¹ [Tr(J Q'_{m-1}) + Tr(J Q_m Jᵀ)]` for `m < n` and `0` for `m > n`, then
`P_{m-1} = q_m C + P'_{m-1} Jᵀ − J P'_{m-1} − J P_m Jᵀ`. The matrices `Q'`, `Q` follow the same
formulas with `C` replaced by the identity. At `m = 0` the state is unchanged. Rawat and Martiniani
(Phys. Rev. Research 6 (2024), 043179, Theorem 1) define this only for a linear time-invariant
system `dx = A x dt + L dW` at a stable fixed point, with all eigenvalues of the Jacobian `A` of
negative real part and `C = L D Lᵀ` for the diagonal noise matrix `D`; the wanted theorem below
writes `A = −J`. Here `J` and `C` are arbitrary real `n × n` matrices.
