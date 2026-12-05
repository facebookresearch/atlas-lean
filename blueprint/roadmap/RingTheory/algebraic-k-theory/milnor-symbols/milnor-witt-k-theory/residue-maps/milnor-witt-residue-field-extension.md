# Milnor–Witt residues under field extension

Let $E\subset F$ be valued fields, with $v$ on $F$ restricting to $w$ on $E$ with ramification index $e>0$. Write a $w$-uniformizer $\rho=u\pi^e$. Then $\partial_v^\pi(\operatorname{res}\alpha)=e_\epsilon\langle\bar u\rangle\operatorname{res}(\partial_w^\rho\alpha)$. On unramified classes, specialization commutes with the induced residue-field restriction. If $v$ is trivial on $E$, field restrictions are unramified and specialize by $E\to\kappa(v)$.

## Proof sketch

Compare the two residue ring realizations. The map on the auxiliary parameter is $T\mapsto[\bar u]+e_\epsilon\langle\bar u\rangle T$; commutativity follows on $\eta$ and every unit generator. Its $T$ coefficient gives the residue formula. For an unramified class, the source $T$ coefficient is zero, so its constant coefficient specializes by residue restriction. When $v$ is trivial on $E$, all entries are valuation-ring units and the same constant-coefficient calculation applies.

## Depends on

- [The residue ring realization](milnor-witt-residue-ring-realization.md)
- [Specialization on unramified Milnor–Witt classes](milnor-witt-unramified-specialization.md)

## Proof depends on

- [The quadratic integer addition law](../symbol-identities/milnor-witt-quadratic-integer-law.md)

## Sources

- Morel, *A¹-Algebraic Topology over a Field* — [author copy](https://www.math.lmu.de/~morel/Prepublications/A1TopologyLNM.pdf#page=70), Lemma 2.19, pp. 70–71 (the comparison square for the auxiliary rings and the ramification factor); Lemma 1.38 (trivial restriction).
- Morel, *A¹-Algebraic Topology over a Field*, Lecture Notes in Mathematics 2052 (2012) — [published book](https://doi.org/10.1007/978-3-642-29514-0), Lemma 3.19.
