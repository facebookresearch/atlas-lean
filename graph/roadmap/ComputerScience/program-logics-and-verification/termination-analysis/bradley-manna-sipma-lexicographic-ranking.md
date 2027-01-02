# Bradley–Manna–Sipma synthesis of lexicographic linear ranking functions

For guarded loops with linear transitions, lexicographic linear ranking functions with a uniform decrease, together with supporting linear invariants of fixed size, are synthesized completely by solving the constraint systems obtained from Farkas' lemma.

**Theorem (Bradley, Manna and Sipma, 2005).** A *guarded loop* has rational variables $x \in \mathbb Q^n$, an initial condition $\Theta$ and finitely many transitions $\tau_1, \dots, \tau_r$. Here $\Theta$ is a satisfiable conjunction of linear inequalities over $x$, each transition is a conjunction of linear inequalities over $x$ and the next-state variables $x'$, and all these inequalities are non-strict with rational coefficients. An *inductive linear invariant* $I$ is a conjunction of non-strict linear inequalities over $x$ such that $\Theta(x) \Rightarrow I(x)$ (initiation) and, for every transition $\tau$, $I(x) \wedge \tau(x, x') \Rightarrow I(x')$ (consecution). Following Bradley, Manna and Sipma (Definition 5), a *lexicographic linear ranking function* of length $k$ supported by $I$ is a tuple of affine functions $f_1, \dots, f_k$ together with a constant $\varepsilon > 0$ such that for every transition $\tau$ there is an index $j = j(\tau)$ with: (i) $I(x) \wedge \tau(x, x') \Rightarrow f_j(x) \ge 0$; (ii) $I(x) \wedge \tau(x, x') \Rightarrow f_j(x) - f_j(x') \ge \varepsilon$; and (iii) $I(x) \wedge \tau(x, x') \Rightarrow f_i(x) - f_i(x') \ge 0$ for all $i < j$. All these implications are required for all real $x, x'$; in particular they hold for the rational states of the loop. If such $(f_1, \dots, f_k)$ and $I$ exist, every run of the loop from a state satisfying $I$, hence from every initial state, is finite. Moreover (Theorem 2), for fixed $k$ and a fixed number of conjuncts of $I$, the synthesis method is complete: such a ranking function and supporting invariant, with real coefficients, exist if and only if, for some choice of the indices $j(\tau)$, the constraint system obtained by Farkas' lemma from conditions (i)–(iii), initiation and consecution has a real solution, from which they are read off. (Without an initial condition the question would be empty, since the contradictory invariant $0 \le -1$ would support every tuple.)

## Expansion

By Farkas' lemma, an implication $Ax \le b \Rightarrow c^{\mathsf T} x \le d$ between non-strict linear inequalities holds for all real $x$ if and only if there are multipliers of one of two kinds: $\lambda \ge 0$ with $\lambda^{\mathsf T} A = c^{\mathsf T}$ and $\lambda^{\mathsf T} b \le d$, which express the conclusion as a combination of the premises, or $\mu \ge 0$ with $\mu^{\mathsf T} A = 0$ and $\mu^{\mathsf T} b = -1$, which show that the premises contradict each other. The second kind cannot be left out: $0 \le -1$ implies $x \le 0$, but no multiple of the premise has the left-hand side $x$. For a loop the second kind describes a transition that can never be taken from a state satisfying $I$ (the *disabled* case of the paper), so each transition contributes a disjunction of this case with the constraints for consecution and (i)–(iii). This turns the conditions into constraints on the unknown template coefficients and the multipliers. When the invariant is fixed in advance and the assignment $j(\cdot)$ of transitions to components is fixed, the constraints are linear and solved by linear programming; with the invariant itself a template, products of invariant coefficients and multipliers make the system nonlinear (bilinear), as discussed in Section 5 of the paper, and it is solved over the reals.

Termination follows because along a run the vector $(f_1, \dots, f_k)$ never increases in an earlier component while some component that is nonnegative before the step decreases by at least $\varepsilon$: an infinite run would yield an infinite descent in the lexicographic order on vectors whose decreasing components are bounded below, which is impossible.

Key unstated prerequisites needed before this node is ready for formalization:

- Farkas' lemma for implications between systems of linear inequalities over the reals, including contradictory premises
- Lexicographic descent with a uniform decrement $\varepsilon > 0$ and nonnegative decreasing components
- Inductive linear invariants of guarded loops, with initiation and consecution

## Depends on

None.

## Proof depends on

- [Farkas certificates for linear rational arithmetic](../../../TheoryOfComputation/decision-procedures/satisfiability-modulo-theories/farkas-certificates-for-linear-rational.md)
- [Quantifier elimination over the reals](../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/qe.md)

## Sources

- A. R. Bradley, Z. Manna and H. B. Sipma, "Linear ranking with reachability", in *Computer Aided Verification (CAV 2005)*, Lecture Notes in Computer Science 3576, Springer (2005), 491–504, [doi:10.1007/11513988_48](https://doi.org/10.1007/11513988_48) (Definitions 3, 5 and 6, Theorems 1 and 2, and Section 5).
