# The ring radical annihilates every semisimple module

Let $R$ be a unital ring and $M$ a semisimple left $R$-module, so every submodule of $M$ has a complement. Let $J(R)$ be the Jacobson radical of $R$ and $\operatorname{Ann}_R(M)=\{a\in R: ax=0\text{ for all }x\in M\}$. Then

$$J(R)\subseteq\operatorname{Ann}_R(M).$$

Thus every scalar in the radical kills every vector in this particular module. Equality with the annihilator of a single module is not asserted. For the characterization that quantifies over *all simple* modules, see [The radical consists of the elements annihilating every simple module](../../../../RepresentationTheory/representations-of-groups/modular-representations-of-finite-groups/radical-annihilates-all-simple-modules.md).

## Sources

- Peter Webb, [*A Course in Finite Group Representation Theory*](https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf), author’s version of 23 February 2016, Proposition 6.3.2(1), p. 91, for the annihilation of simple modules over an arbitrary ring. The full inclusion for a semisimple module, with no finite-dimensionality assumption, is the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsSemisimpleModule.jacobson_le_annihilator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Semiprimary.lean#L47 "IsSemisimpleModule.jacobson_le_annihilator").
