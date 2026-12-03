# Milnor–Witt residues under field extension

Let E⊂F be valued fields, with v on F restricting to w on E with ramification index e>0. Write a w-uniformizer rho=u pi^e. Then partial_v^pi(res alpha)=e_epsilon⟨ubar⟩res(partial_w^rho alpha). On unramified classes, specialization commutes with the induced residue-field restriction. If v is trivial on E, field restrictions are unramified and specialize by E→kappa(v).

## Proof sketch

Compare the two residue ring realizations. The map on the auxiliary parameter is T↦[ubar]+e_epsilon⟨ubar⟩T; check commutativity on eta and every unit generator. Its T coefficient is the displayed formula. For an unramified class the source T coefficient is zero, so its constant coefficient specializes by residue restriction. When v is trivial on E all entries are valuation-ring units and the same constant-coefficient calculation applies.

## Depends on

- [The residue ring realization](milnor-witt-residue-ring-realization.md)
- [Specialization on unramified Milnor–Witt classes](milnor-witt-unramified-specialization.md)

## Proof depends on

- [The quadratic integer addition law](../symbol-identities/milnor-witt-quadratic-integer-law.md)

## Sources

- Morel, A¹-Algebraic Topology over a Field, Lecture Notes in Mathematics2052 (2012) — [source edition](https://doi.org/10.1007/978-3-642-29514-0), Published Lemma3.19; checked author Lemma2.19 and its auxiliary-ring square, printed p.70; author Lemma1.38 for the trivial restriction case.
