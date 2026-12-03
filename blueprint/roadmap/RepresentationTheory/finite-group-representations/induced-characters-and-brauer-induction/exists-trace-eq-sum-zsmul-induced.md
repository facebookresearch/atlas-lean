# Brauer's induction theorem for arbitrary subgroups

For a finite group `G` and a
complex representation `ρ : G →* GL (Fin n) ℂ`, there are finitely many subgroups `H i`, linear
characters `ψ i : H i →* ℂˣ` and integers `a i : ℤ` such that the character `g ↦ trace (ρ g)`
is `∑ i, a i * induced (H i) (ψ i)`, each `ψ i` extended by zero off `H i` and induced over
`ℂ`. Written out by the Frobenius formula, this says that for all `g : G`,
`trace (ρ g) = ∑ i, a i * (|H i|⁻¹ * ∑ x : G, [x⁻¹ * g * x ∈ H i] * ψ i (x⁻¹ * g * x))`,
which is `BrauerInduction.exists_trace_eq_sum_zsmul_induced_linearCharacter`. The subgroups
`H i` need not be elementary.
