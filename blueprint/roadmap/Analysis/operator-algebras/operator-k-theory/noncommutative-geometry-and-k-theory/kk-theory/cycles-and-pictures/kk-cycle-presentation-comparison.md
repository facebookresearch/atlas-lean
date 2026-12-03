# Hilbert-module and standard-module KK presentations

For separable complex A,B with trivial grading, the graded Hilbert-module quotient
defining KK₀(A,B) is canonically isomorphic to Higson’s quotient of triples (φ₊,φ₋,U) in
M(K⊗B), where Uφ₊(a)−φ₋(a)U, φ₊(a)(U*U−1), and φ₋(a)(UU*−1) lie in K⊗B. The isomorphism
respects direct sum, homotopy, unitary equivalence, degenerate cycles, and the classes
of *-homomorphisms.

## Proof sketch

Add a degenerate standard module and apply graded Kasparov stabilization. Identify
adjointable operators on H_B with M(K⊗B), split the grading into its two eigenspaces,
and write the odd operator in off-diagonal blocks. The reverse block construction gives
the inverse on classes. Separability makes B sigma-unital; no non-sigma-unital
comparison is claimed.

## Depends on

- [The Kasparov groups](../universal-properties/kk-groups.md)
- [Standard](../../../../../not-yet-classified/standard/standard.md)
- [End](../../../../../not-yet-classified/adjointable/end.md)
- [Compact End](../../../../../not-yet-classified/compact/compact-end.md)
- [Grading of a multiplier algebra](../../../../../not-yet-classified/multiplier/multiplier.md)

## Proof depends on

- [Standard-module operators as stabilized multipliers](../universal-properties/standard-module-operator-multiplier-comparison.md)
- [Graded Hilbert-module absorption](../../../projections-and-k-zero/graded-hilbert-module-absorption.md)

## Sources

- Nigel Higson, A characterization of KK-theory, Pacific Journal of Mathematics 126(2) (1987), 253–276 — [checked edition](https://msp.org/pjm/1987/126-2/pjm-v126-n2-p04-s.pdf), Appendix A1, pp.271–272, including the explicit comparison with Kasparov’s Hilbert-module definition.
- Bruce Blackadar, K-Theory for Operator Algebras, 2nd edition, Cambridge University Press, 1998 (MSRI Publications 5), author corrected copy — [checked edition](https://bruceblackadar.com/Mathematics/book6.pdf), Proposition 17.4.1, p.152; §§17.5.1–17.5.3.
