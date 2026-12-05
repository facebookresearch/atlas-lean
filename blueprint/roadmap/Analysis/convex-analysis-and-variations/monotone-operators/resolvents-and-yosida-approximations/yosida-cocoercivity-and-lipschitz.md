# Cocoercivity and Lipschitz continuity of Yosida approximations

For all z,w∈H, ⟨A_λz-A_λw,z-w⟩≥λ||A_λz-A_λw||². Thus A_λ is monotone and globally λ^-1-Lipschitz.

## Proof sketch

Put a=A_λz, b=A_λw, x=J_λz and y=J_λw. Monotonicity gives ⟨a-b,x-y⟩≥0, and z-w=(x-y)+λ(a-b). Taking the pairing proves cocoercivity. Cauchy–Schwarz gives the Lipschitz bound; no division is needed when a=b.

## Depends on

- [Yosida approximation of a maximal monotone relation](nonlinear-yosida-approximation.md)

## Sources

- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming170(2018),177–206, DOI10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), Theorem1.3, equation(1.7) and the reflected-resolvent equivalence, printed p.179; direct displacement calculation.
