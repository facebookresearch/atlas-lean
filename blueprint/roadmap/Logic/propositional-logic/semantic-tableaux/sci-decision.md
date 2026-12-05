# The complexity of SCI satisfiability and validity

Given one propositional SCI formula, deciding whether some interpretation designates it is NP-complete. Deciding whether every interpretation designates it is coNP-complete. The short object to guess for satisfiability is one open branch, not the whole search tree.

**Input.** Encode the finite syntax tree in prefix order with one fixed tag for each of atom, negation, implication and identity, and a self-delimiting binary index after each atom tag. For example, prefix the binary digits of a positive index by their length in unary and a separator. The arities determine the parse. Check syntax first; take malformed strings to be no-instances in each problem. With $L$ input bits there are $n\le L$ subformula *occurrences*, counting repeats. The size bound is for this explicit primitive syntax, not a circuit or a string of recursively shared abbreviations.

**Why a tableau decides.** These are four separate facts about $T_{\mathrm{SCI}}$ (Golińska-Pilarek, Huuskonen and Zawidzki, §3):

1. **Soundness (Theorem 1):** a satisfying interpretation can be followed through some choice at each split. Its label equalities respect the operations, so that path cannot close. A closed tableau for a positive root rules out satisfaction.
2. **Completeness (Theorem 2 and §3.2):** An open fully expanded branch yields an SCI model and assignment realizing its labels. In the validity formulation, a valid formula has a closed tableau starting with a negative label. An arbitrary *unfinished* open branch is not a certificate.
3. **Termination (Theorem 3):** only decomposition creates labels, at most one per input occurrence per branch. Equality rules add at most $n^2$ ordered equations. No rule repeats on expanded premises, so each branch takes at most $n+n^2+1$ applications including closure. Branching is finite, hence so is the tree.
4. **Complexity (Corollary 1 and Theorem 4):** guess a child at each split on one branch. Check the signed decompositions, equality closure, congruence, disequalities and exhaustion of applicable rules. A label or occurrence can be named by an index; each rule has boundedly many premises, so enumerating matching tuples among polynomially many labels is polynomial. By soundness and completeness this polynomial certificate exists exactly for satisfiable inputs. A deterministic search may visit many different branches; their individual length is not a polynomial bound on the entire search.

**Hardness.** Reduce classical CNF-SAT. Keep the atom indices, express $A\lor B$ as $\neg A\to B$ and $A\land B$ as $\neg(A\to\neg B)$. Each such expansion uses each child once, so output length is linear up to the choice of atom encoding. Empty conjunction and empty disjunction can be sent to $p\to p$ and $\neg(p\to p)$ respectively; a malformed CNF encoding can be sent to the latter. Classical truth assignments lift to the two-element SCI model, and SCI assignments project back to Boolean ones on this identity-free output. Thus this is a polynomial many-one reduction in both the yes- and no-cases. Cook–Levin supplies NP-hardness of the input problem.

**Corollary for validity.** On a well-formed input $F$, non-validity of $F$ is exactly satisfiability of $\neg F$. Conversely $F$ is unsatisfiable exactly when $\neg F$ is valid. Negation adds one node. These maps give coNP membership and hardness; for the complement reduction on a malformed input, return a fixed valid formula such as $p\to p$ instead. No complexity claim here concerns propositional quantification or modal SCI.

## Depends on

- [SCI formulas and denotations](sci-denotations.md)
- [Cook–Levin: SAT is NP-complete](../../../TheoryOfComputation/np-completeness/cook-levin/cook-levin-sat-np-complete.md)

## Proof depends on

- [Signed tableaux and branch models](sci-signed-tableaux.md)
- [Conservativity on the classical language](sci-conservativity.md)
- [Cook–Levin: SAT is NP-complete](../../../TheoryOfComputation/np-completeness/cook-levin/cook-levin-sat-np-complete.md)

## Sources

- Golińska-Pilarek, Huuskonen and Zawidzki, [CADE-28 (2021)](https://doi.org/10.1007/978-3-030-79876-5_3), [arXiv:2104.14697v1](https://arxiv.org/abs/2104.14697), §§3.1–3.3, Theorems 1–4 and Corollary 1. The explicit encoding and the negation reduction spell out the size measure and the dual validity bound.
