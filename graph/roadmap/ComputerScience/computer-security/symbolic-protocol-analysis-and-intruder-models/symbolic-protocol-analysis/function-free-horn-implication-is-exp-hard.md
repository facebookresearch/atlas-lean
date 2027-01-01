# Implication of function-free Horn clauses is EXP-hard

**Lemma (Durgin, Lincoln, Mitchell and Scedrov).** Call a *Horn clause without function symbols or existential quantifiers* a closed
first-order formula

$$\forall x_1 \dots \forall x_i\, \bigl[(\alpha_1 \wedge \dots \wedge \alpha_k) \Rightarrow (\beta_1 \wedge \dots \wedge \beta_l)\bigr]$$

with $i, k \ge 0$ and $l \ge 1$, where every $\alpha_p$ and $\beta_q$ is an atomic formula $P(t_1, \dots, t_m)$ built from a predicate symbol whose
arguments $t_r$ are variables or constants. An empty body ($k = 0$) reads as true, so such a clause asserts its head for all values of its
variables; variables of the head need not occur in the body. The implication problem asks, given a finite set $H$ of such clauses and an atomic
formula $A(b_1, \dots, b_m)$ whose arguments are constants, whether $H$ logically implies $A(b_1, \dots, b_m)$. This problem is
[EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)-hard: every decision problem in EXP reduces to it by a
[polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md).

## Depends on

- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Remarks

The source's claims beyond the statement above. The proof encodes the computation tableau of a deterministic Turing machine that runs in
time $2^{n^c}$ on inputs of length $n$, naming its cells by tuples of bits, as Horn clauses of this form from which an atom $\mathrm{ACCEPT}$
follows exactly when the machine accepts its input (Appendix A.2 and Lemma A.3).

## Sources

- N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, "Multiset rewriting and the complexity of bounded security protocols", *Journal of Computer Security* 12(2):247–311, 2004, copy at <http://www-cs-students.stanford.edu/~nad/papers/msr-jcs215.pdf>: Appendix A.2 (pp. 305–308), the Horn-clause encoding of a deterministic Turing machine running in exponential time, Lemma A.3 (p. 307) and Lemma A.4 (p. 308); Section 5.5.1 (p. 287) for the form of existential Horn clauses, of which these are the clauses with no existential quantifier, and the proof of Lemma 5.4 (p. 290) for clauses with empty body, read as true.
