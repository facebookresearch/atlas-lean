# Hadamard gate on qubit `j`

The matrix on `ℂ^(F₂ⁿ)` whose entry in row `u` and column `v`
is `(1/√2) (-1)^(u_j v_j)` when `u` and `v` agree off qubit `j`
(`Function.update u j 0 = Function.update v j 0`), and `0` otherwise: the gate
`H = (1/√2) [[1, 1], [1, -1]]` on qubit `j` and the identity on the other qubits.
