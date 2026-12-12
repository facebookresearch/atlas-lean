# Ngm V

Transfer matrix at `S = N`, with rows and columns ordered `(E, I, I_u, H_R, H_D)` and the exit
rates `γ` in the same order on its diagonal. Cases leave `E` for `I` at rate `γ_E`, and leave `I` at
rate `γ_I`, a fraction `1 - θ` into `I_u`, `θ - ω` into `H_R` and `ω` into `H_D`. So its
off-diagonal entries are `-γ_E` at `(I, E)`, `-(1 - θ) γ_I` at `(I_u, I)`, `-(θ - ω) γ_I` at
`(H_R, I)` and `-ω γ_I` at `(H_D, I)`, and all others are zero. New infections enter only `E` and
are not part of this matrix.
