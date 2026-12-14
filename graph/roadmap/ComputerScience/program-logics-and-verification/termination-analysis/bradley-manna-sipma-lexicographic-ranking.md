# Bradley–Manna–Sipma synthesis of lexicographic linear ranking functions

For guarded loops with linear transitions, lexicographic linear ranking functions with a uniform decrease, together with supporting linear invariants of fixed size, are synthesized completely by solving the constraint systems obtained from Farkas' lemma.

**Theorem (Bradley, Manna and Sipma, 2005).** A *guarded loop* has rational variables $x \in \mathbb Q^n$ and finitely many transitions $\tau_1, \dots, \tau_r$, each a conjunction of linear inequalities over $x$ and the next-state variables $x'$. Following Bradley, Manna and Sipma (Definition 5), a *lexicographic linear ranking function* of length $k$ supported by an inductive linear invariant $I$ (a conjunction of linear inequalities over $x$) is a tuple of affine functions $f_1, \dots, f_k$ together with a constant $\varepsilon > 0$ such that for every transition $\tau$ there is an index $j = j(\tau)$ with: (i) $I(x) \wedge \tau(x, x') \Rightarrow f_j(x) \ge 0$; (ii) $I(x) \wedge \tau(x, x') \Rightarrow f_j(x) - f_j(x') \ge \varepsilon$; and (iii) $I(x) \wedge \tau(x, x') \Rightarrow f_i(x) - f_i(x') \ge 0$ for all $i < j$. If such $(f_1, \dots, f_k)$ and $I$ exist, every run of the loop from a state satisfying $I$ is finite. Moreover (Theorem 2), for fixed $k$ and a fixed number of conjuncts of $I$, the synthesis method is complete: such a ranking function and supporting invariant exist if and only if the constraint system obtained from conditions (i)–(iii) and the inductiveness of $I$ by Farkas' lemma has a real solution, from which they are read off.

## Expansion

By Farkas' lemma, each implication between conjunctions of linear inequalities is equivalent to the existence of nonnegative multipliers expressing the conclusion as a combination of the premises, which turns the conditions into constraints on the unknown template coefficients and the multipliers. When the invariant is fixed in advance and the assignment $j(\cdot)$ of transitions to components is fixed, the constraints are linear and solved by linear programming; with the invariant itself a template, products of invariant coefficients and multipliers make the system nonlinear (bilinear), as discussed in Section 5.3 of the paper, and it is solved over the reals.

Termination follows because along a run the vector $(f_1, \dots, f_k)$ never increases in an earlier component while some component that is nonnegative before the step decreases by at least $\varepsilon$: an infinite run would yield an infinite descent in the lexicographic order on vectors whose decreasing components are bounded below, which is impossible.

Key unstated prerequisites needed before this node is ready for formalization:

- Farkas' lemma for implications between systems of linear inequalities
- Lexicographic descent with a uniform decrement $\varepsilon > 0$ and nonnegative decreasing components
- Inductive linear invariants of guarded loops

## Depends on

None.

## Proof depends on

- [Farkas certificates for linear rational arithmetic](../../../TheoryOfComputation/decision-procedures/satisfiability-modulo-theories/farkas-certificates-for-linear-rational.md)
- [Quantifier elimination over the reals](../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/qe.md)

## Sources

- A. R. Bradley, Z. Manna and H. B. Sipma, "Linear ranking with reachability", in *Computer Aided Verification (CAV 2005)*, Lecture Notes in Computer Science 3576, Springer (2005), 491–504, [doi:10.1007/11513988_48](https://doi.org/10.1007/11513988_48) (Definition 5, Theorem 2 and Section 5.3).
