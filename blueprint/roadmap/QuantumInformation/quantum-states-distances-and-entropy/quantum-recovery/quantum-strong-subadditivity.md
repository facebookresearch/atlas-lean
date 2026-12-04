# Strong subadditivity of quantum entropy

For every finite-dimensional complex tripartite density matrix ρ_ABC, I(A:C|B)_ρ≥0.
Equivalently H(AB)+H(BC)≥H(B)+H(ABC).

## Proof sketch

Apply relative-entropy monotonicity under the partial trace to ρ_ABC and I_A/d_A⊗ρ_BC.
Expand the two relative entropies; the log d_A terms cancel. Support inclusion is ensured
by the marginal support.

## Depends on

- [Quantum conditional mutual information](quantum-conditional-mutual-information.md)

## Proof depends on

- [Monotonicity of quantum relative entropy under partial trace](../quantum-relative-entropy/relative-entropy-partial-trace-monotonicity.md)

## Sources

- John Watrous, The Theory of Quantum Information, Cambridge University Press, 2018 — [checked edition](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf), Theorem 5.36 and proof via 5.35, equations 5.181–5.185, pp.281–282.
