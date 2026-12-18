# Function-free Horn implication is EXP-hard

The input is a finite set $H$ of first-order clauses and one ground atom $G$, all written out.
Each clause is the universal closure of an implication

$$
A_1 \land \cdots \land A_m \;\Longrightarrow\; B_1 \land \cdots \land B_s,
$$

where $m \ge 0$, $s \ge 1$ and an empty premise means true. Each atom applies a predicate
to variables or constants only, and $G$ has no variables. There are no existential quantifiers.
Predicate arities may vary with the input, and nullary predicates are allowed.

**Lemma.** Deciding whether $H$ implies $G$, that is, whether $G$ holds in every structure
satisfying all the clauses of $H$, is EXP-hard. Every decision problem in EXP admits a
polynomial-time many-one reduction to this problem.

## Depends on

- [The class EXP](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)
- [Polynomial-time many-one reduction](../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Sources

- N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov,
  [*Multiset rewriting and the complexity of bounded security protocols*](http://theory.stanford.edu/people/jcm/papers/msr-jcs.ps),
  *Journal of Computer Security* 12(2), 2004, 247–311, locators in the authors' version of 6 June 2003 linked from
  [Mitchell's publications list](http://theory.stanford.edu/people/jcm/publications.htm):
  §5.5.1, pp. 41–45 (clause form with the existential block empty and the case of a true
  premise), §5.5.3, p. 46 (size of the theory), and Appendix A.2, pp. 62–65 (predicate
  arguments, the nullary goal and the hardness statement of Lemma A.4). The display on
  p. 63 lists the initial blank cells individually, not as a polynomial-size set of clauses.
