# Secrecy with boundedly many nonces is EXP-hard for fact size in binary

**Theorem (Durgin, Lincoln, Mitchell and Scedrov).** For [restricted protocol theories](restricted-protocol-theories-and-secrecy-problems.md) with no disequality tests, consider the secrecy
problem $S_{\mathrm{nonce}b}$, in which the number $n$ of protocol nonces and the fact size $k$ are given while the number of role instances is unbounded. With $k$ given in binary, it is
[EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)-hard: every decision problem in EXP reduces to it by a
[polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md), whose output instances have a
fact-size bound $k$ exponential in the size of the original input.

The source states this lower bound together with the [upper bound for $k$ given in unary](secrecy-with-boundedly-many-nonces-is-in-exp.md) as DEXPTIME-completeness of $S_{\mathrm{nonce}b}$
(Theorem 2); the two bounds hold for different encodings of $k$.

## Depends on

- [Restricted protocol theories and their secrecy problems](restricted-protocol-theories-and-secrecy-problems.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [Implication of function-free Horn clauses is EXP-hard](function-free-horn-implication-is-exp-hard.md)

## Remarks

The source's claims beyond the statement above. The reduction maps a finite set $H$ of Horn clauses without function symbols or existential quantifiers to a protocol theory in
restricted form, computable in polynomial time and using no protocol or intruder nonces, such that with the standard two-phase intruder the intruder can learn the encoding of a
formula exactly when the formula is derivable from $H$ (Lemmas 5.3 and 5.4, Section 5.5.1, p. 290, and the proof of Proposition 5.6, p. 293). The source's lower-bound
proofs use neither disequality tests nor intruder nonces (Section 5.5, p. 287).

## Sources

- N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, "Multiset rewriting and the complexity of bounded security protocols", *Journal of Computer Security* 12(2):247–311, 2004, copy at <http://www-cs-students.stanford.edu/~nad/papers/msr-jcs215.pdf>: Section 5, Theorem 2 (p. 281) and Proposition 5.6 (lower bound, Section 5.5.3, p. 293) with the remark after it that the reduction needs fact sizes $k \ge k_w$ exponential in the input.
