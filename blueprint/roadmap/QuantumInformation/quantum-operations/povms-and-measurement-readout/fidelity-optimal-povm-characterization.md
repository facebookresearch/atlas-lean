# Fidelity and optimal POVMs

For finite-dimensional density matrices ρ and σ, root fidelity is the minimum over
finite POVMs (E_b) of Σ_b √(TrρE_b TrσE_b). Choose a polar unitary U with U√ρ√σ=|√ρ√σ|.
A POVM attains the minimum exactly when, for every b with q_b=TrσE_b>0, there is μ_b≥0
with U√ρ√E_b=μ_b√σ√E_b. No proportionality condition is imposed when q_b=0.

## Proof sketch

Apply Hilbert–Schmidt Cauchy–Schwarz and then the triangle inequality. If q_b>0,
equality requires the two Hilbert–Schmidt operators to be proportional with a
nonnegative phase. If q_b=0, √σ√E_b=0, so this term has zero overlap and imposes no
proportionality condition on the other operator. For invertible σ, spectral projectors
of σ^{-1/2}|√ρ√σ|σ^{-1/2} attain the bound. For singular σ separate its kernel and use
the supported construction. This corrects the finite-proportionality wording of the
source on zero-probability effects and supports singular broadcasting outputs with
positive marginal outcome probabilities.

## Depends on

- [Positive-operator-valued measurements and the Born rule](povm-and-born-rule.md)
- [Fidelity of positive semidefinite matrices](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/root-fidelity.md)

## Sources

- Howard Barnum, Carlton Caves, Christopher Fuchs, Richard Jozsa and Benjamin Schumacher, Noncommuting mixed states cannot be broadcast, Physical Review Letters 76 (1996), 2818–2821 — [checked edition](https://arxiv.org/abs/quant-ph/9511010), Equations (5)–(11) and proof, author-copy pp.4–6.
