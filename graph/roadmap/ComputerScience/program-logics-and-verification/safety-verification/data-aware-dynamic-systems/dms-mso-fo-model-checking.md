# MSO-FO model checking on infinite DMS runs

For a database-manipulating system $S$, an infinite run is the sequence $(I_k)_{k\ge 0}$ of database instances along an infinite execution from its initial configuration. MSO-FO is monadic second-order logic on the positions of such a run, with first-order queries about the instances at individual positions. Position variables $x,y$ range over the nonnegative integers, set variables $X$ range over sets of positions, and data variables $u$ take values in the data domain of $S$.

The atoms are $x<y$, $x\in X$, and $Q@x$, where $Q$ is a first-order query with equality over the schema of $S$. The first two atoms use the usual order and membership. At an assignment of the variables, $Q@x$ evaluates $Q$ on the instance at the assigned position $x$, using the database-query semantics of $S$ and the assigned values of the free data variables of $Q$. Formulas are formed from these atoms by negation, conjunction, existential quantification over positions and sets of positions, and the data quantifier $\exists^{\mathrm{g}}u$. This last quantifier ranges over the union of the active domains of all instances on the run, where an instance's active domain consists of the data values occurring in its facts. Universal quantification abbreviates negated existential quantification of the negated formula.

The universal MSO-FO model-checking problem has inputs $(S,\varphi)$, where $\varphi$ is an MSO-FO formula over the schema of $S$ with no free variables. The pair is a positive instance exactly when every infinite run of $S$ satisfies $\varphi$.

## Depends on

- [Database-manipulating systems](database-manipulating-systems.md)

## Proof depends on

None.

## Sources

- Parosh Aziz Abdulla, C. Aiswarya, Mohamed Faouzi Atig, Marco Montali, and Othmane Rezine, "Recency-Bounded Verification of Dynamic Database-Driven Systems", PODS (2016), doi:10.1145/2902251.2902300; arXiv:1604.03413v1, Section 4, Syntax, Semantics, and Model checking, p. 4.
