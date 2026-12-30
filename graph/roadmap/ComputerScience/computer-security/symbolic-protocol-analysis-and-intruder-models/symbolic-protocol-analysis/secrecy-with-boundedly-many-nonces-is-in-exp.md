# Secrecy with boundedly many nonces is in EXP for fact size in unary

**Theorem (Durgin, Lincoln, Mitchell and Scedrov).** For [restricted protocol theories](restricted-protocol-theories-and-secrecy-problems.md) with no disequality tests, consider the secrecy
problem $S_{\mathrm{nonce}b}$, in which the number $n$ of protocol nonces and the fact size $k$ are given while the number of role instances is unbounded. With $k$ given in unary, it
belongs to [EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md) (DEXPTIME).

With $k$ given in binary, the same problem is [EXP-hard](secrecy-with-boundedly-many-nonces-is-exp-hard.md).

## Depends on

- [Restricted protocol theories and their secrecy problems](restricted-protocol-theories-and-secrecy-problems.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Remarks

The source's claims beyond the statement above. Since role instances can always be regenerated and messages replayed, the decision procedure of the proof treats every fact as
persistent and saturates the set of ground facts of size at most $k$ obtainable from the initial facts; it runs in time $O((\lVert T\rVert + \lVert\mathcal M\rVert + n)^k)$, where
$\lVert T\rVert$ and $\lVert\mathcal M\rVert$ are the sizes of the protocol theory and of the intruder theory (proof of Proposition 5.2, Section 5.4.2, pp. 283–284).

## Sources

- N. Durgin, P. Lincoln, J. Mitchell and A. Scedrov, "Multiset rewriting and the complexity of bounded security protocols", *Journal of Computer Security* 12(2):247–311, 2004, copy at <http://www-cs-students.stanford.edu/~nad/papers/msr-jcs215.pdf>: Section 5, Theorem 2 (p. 281) and Proposition 5.2 with its proof (upper bound, Section 5.4.2, pp. 283–284).
