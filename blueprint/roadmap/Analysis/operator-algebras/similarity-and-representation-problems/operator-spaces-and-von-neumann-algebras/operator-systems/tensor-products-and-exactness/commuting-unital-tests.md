# Unital tests suffice for the commuting tensor cones

A matrix over S⊙T is positive under every product of commuting CP maps S,T→B(H) if and
only if it is positive under every product of commuting UCP maps.

## Proof sketch

The zero tensor-factor case is trivial. Otherwise choose scalar states f,g and replace
phi,psi by phi+epsilon f I, psi+epsilon g I. Their positive values at the units are
invertible and commute with the opposite ranges, so conjugation by their inverse square
roots makes them UCP with commuting ranges. Undo the conjugation, then let epsilon tend
to zero in the closed positive operator cone.

## Depends on

- [Commuting operator-system tensor product](commuting-tensor-product.md)
- [Unital completely positive maps](../matrix-order-and-positive-maps/unital-completely-positive-map.md)
- [States on complex C*-algebras](../../../../gns-construction/cstar-state.md)
- [Continuous functional calculus for a normal element](../../../../operator-k-theory/cstar-algebra-structure/functional-calculus/continuous-functional-calculus.md)

## Sources

- Ali S. Kavruk, Vern I. Paulsen, Ivan G. Todorov and Mark Tomforde, Tensor products of operator systems, Journal of Functional Analysis 261 (2011), 267–299, DOI 10.1016/j.jfa.2011.03.014; arXiv:0910.2210 0910.2210v3 fixed author version — [checked edition](https://arxiv.org/pdf/0910.2210v3), §6 CP-map tests and Theorem 6.4.
- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), II.6.2 state positivity and II.2.3 positive functional calculus.
