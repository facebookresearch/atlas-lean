# Projection resolution of a bounded normal operator

A bounded normal operator N on an arbitrary complex Hilbert space has a unique
normalized PVM E on its compact spectrum such that N=integral z dE(z). Its bounded
measurable spectral integral has the usual star representation and sends the coordinate
function to N. For the zero Hilbert space the zero PVM on the empty spectrum gives the
same assertion.

## Proof sketch

Continuous functional calculus of N gives coefficient Riesz measures mu_(x,y); their
variation bounds, polarization and positivity make bounded-Borel integration a bounded
operator psi(f). The identity h*mu_(x,y)=mu_(h(N)x,y) for continuous h and uniqueness of
regular measures imply the corresponding identity for arbitrary bounded f by testing
continuous h. It gives psi(fg)=psi(f)psi(g) without asserting that every Borel function
is a one-step pointwise limit of continuous functions. Set E(B)=psi(1_B); projections,
normalization and strong countable additivity follow from the algebra laws and scalar
dominated convergence. Continuous coefficients determine E uniquely. This proof uses no
Hilbert basis; the zero space is the zero construction.

## Depends on

- [Real and complex Hilbert spaces](../../../hilbert-spaces/hilbert-space.md)
- [Bounded linear operators between normed spaces](../../bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)
- [Projection-valued measures on a Hilbert space](../projection-valued-measures.md)

## Proof depends on

- [Continuous functional calculus for a normal element](../../../operator-algebras/cstar-algebra-structure/functional-calculus/continuous-functional-calculus.md)
- [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md)
- [The bounded measurable spectral star representation](bounded-borel-functional-calculus.md)
- [Finite measures are determined by integrals of bounded continuous functions](../../../../MeasureTheory/measures/regular-measures/measures-determined-by-continuous-integrals.md)

## Sources

- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences 122, Springer, 2006; corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), I.6.2.1–I.6.2.4, especially Theorem I.6.2.2, printed pp.26–27.
- Frédéric Paulin, Compléments de théorie spectrale et d’analyse harmonique, Université Paris-Sud/Paris-Saclay Magistère and Master course, 2018–2019 — [checked edition](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), Theorem 1.54 coefficient-Riesz proof, printed pp.64–66; normal-CFC generalization explicitly supplied.
