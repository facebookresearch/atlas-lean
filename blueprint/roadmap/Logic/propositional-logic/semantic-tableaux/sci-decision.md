# SCI satisfiability is NP-complete

Given one propositional SCI formula, deciding whether some interpretation designates it is NP-complete. The short object to guess for satisfiability is one open branch, not the whole search tree.

**Input.** Encode the finite syntax tree in prefix order with one fixed tag for each of atom, negation, implication and identity, and a self-delimiting binary index after each atom tag. For example, prefix the binary digits of a positive index by their length in unary and a separator. The arities determine the parse. Check syntax first; take malformed strings to be no-instances for satisfiability. With $L$ input bits there are $n\le L$ subformula *occurrences*, counting repeats. The size bound is for this explicit primitive syntax, not a circuit or a string of recursively shared abbreviations.

**Why a tableau decides.** These are four separate facts about $T_{\mathrm{SCI}}$ (Golińska-Pilarek, Huuskonen and Zawidzki, §3):

1. **Soundness (§3.2):** a satisfying interpretation can be followed through some choice at each split. Its label equalities respect the operations, so that path cannot close. A closed tableau for a positive root rules out satisfaction.
2. **Completeness (§3.2):** an open fully expanded branch yields an SCI model and assignment realizing its labels. In the validity formulation, a valid formula has a closed tableau starting with a negative label. An arbitrary *unfinished* open branch is not a certificate.
3. **Termination (§3.3):** only decomposition creates labels, at most one per input occurrence per branch. Equality rules add at most $n^2$ ordered equations. No rule repeats on expanded premises, so each branch takes at most $n+n^2+1$ applications including closure. Branching is finite, hence so is the tree.
4. **Complexity (§3.3):** guess a child at each split on one branch. Check the signed decompositions, equality closure, congruence, disequalities and exhaustion of applicable rules. A label or occurrence can be named by an index; each rule has boundedly many premises, so enumerating matching tuples among polynomially many labels is polynomial. By soundness and completeness this polynomial certificate exists exactly for satisfiable inputs. A deterministic search may visit many different branches; their individual length is not a polynomial bound on the entire search.

**Hardness.** Reduce classical CNF-SAT. Keep the atom indices, express $A\lor B$ as $\neg A\to B$ and $A\land B$ as $\neg(A\to\neg B)$. Each such expansion uses each child once, so output length is linear up to the choice of atom encoding. Empty conjunction and empty disjunction can be sent to $p\to p$ and $\neg(p\to p)$ respectively; a malformed CNF encoding can be sent to the latter. Classical truth assignments lift to the two-element SCI model, and SCI assignments project back to Boolean ones on this identity-free output. Thus this is a polynomial many-one reduction in both the yes- and no-cases. Cook–Levin supplies NP-hardness of the input problem.

## Expansion

**Derived corollary: propositional SCI validity is coNP-complete.** This is a consequence of the satisfiability theorem, not a second theorem stated in §3.3. For a well-formed $F$, non-validity of $F$ is equivalent to satisfiability of $\neg F$. Non-validity thus belongs to NP; on malformed input (a no-instance of validity), accept immediately. By the [definition of coNP](../../../TheoryOfComputation/structural-complexity/time-and-space-classes/the-classes-p-np-and-conp/co-np.md), validity belongs to coNP.

For hardness reduce the complement of SCI satisfiability to validity: map a well-formed $F$ to $\neg F$, which is valid exactly when $F$ is unsatisfiable. Map a malformed string, which also belongs to the complement, to the fixed valid formula $p\to p$. Parsing is polynomial and negation adds only one node. No complexity claim here concerns propositional quantification or modal SCI.

## Depends on

- [SCI formulas and denotations](sci-denotations.md)
- [Cook–Levin: SAT is NP-complete](../../../TheoryOfComputation/structural-complexity/cook-levin-and-np-theory/cook-levin-for-dense-cnf-sat-on-the-canonical-cl/cook-levin-sat-np-complete.md)

## Proof depends on

- [Signed tableaux and branch models](sci-signed-tableaux.md)
- [Conservativity on the classical language](sci-conservativity.md)
- [Cook–Levin: SAT is NP-complete](../../../TheoryOfComputation/structural-complexity/cook-levin-and-np-theory/cook-levin-for-dense-cnf-sat-on-the-canonical-cl/cook-levin-sat-np-complete.md)

## Sources

- Golińska-Pilarek, Huuskonen and Zawidzki, [CADE-28 (2021)](https://doi.org/10.1007/978-3-030-79876-5_3), §§3.2–3.3: soundness, completeness, termination, polynomial branch size and NP-completeness of satisfiability. In [the arXiv v1 PDF](https://arxiv.org/pdf/2104.14697v1) these are Theorems 1–4 and Corollary 1; [the HTML rendering of v1](https://arxiv.org/html/2104.14697v1) labels the same theorems 3.1–3.4. The validity argument above uses the duality explained in §3.
