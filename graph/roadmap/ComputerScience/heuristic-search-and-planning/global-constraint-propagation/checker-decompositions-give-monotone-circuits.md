# CNF decompositions of consistency checkers give monotone circuits

Use the notions of [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md). If a consistency checker $f_C$ has a CNF decomposition $C_C$ with auxiliary variables $\mathbf y$, then $f_C$ is computed by a
[well-formed](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md) [monotone flat circuit](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md) with $|\mathbf x|$ input gates and
$O\bigl((|\mathbf y| + 1)(|C_C| + 1)\bigr)$ further gates.

## Expansion

This node is still to be broken down. A good expansion states and links the steps of the source:

- clauses containing a negative input literal can be removed without changing what unit propagation derives for $z$;
- along failure derivations, auxiliary variables can be renamed so that unit propagation only sets them to false, after which every clause relevant to deriving
  $\neg z$ has exactly one negative literal;
- a layered monotone circuit, with one OR gate per clause and one AND gate per auxiliary variable and for $z$ in each layer, computes after layer $i$ which of these
  variables are forced false within $i$ breadth-first rounds of unit propagation. Since $z$ is not among the auxiliary variables, $|\mathbf y| + 1$ layers are needed:
  $(\neg y) \wedge (y \vee \neg z)$ has $|\mathbf y| = 1$ and forces $z$ false in the second round.

## Depends on

- [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md)
- [Monotone circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Well-formed flat circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, "Circuit complexity and decompositions of global constraints", *Proceedings of the Twenty-First International Joint Conference on Artificial Intelligence (IJCAI 2009)*, 412–417, [https://www.ijcai.org/proceedings/2009/76](https://www.ijcai.org/proceedings/2009/76), numbering of arXiv:0905.3757v1: Lemmas 2–4 and Corollaries 2–3 of §4, with their proofs; the source uses $|\mathbf y|$ layers and writes $O(n|C_C|)$ (not read; unverified).
