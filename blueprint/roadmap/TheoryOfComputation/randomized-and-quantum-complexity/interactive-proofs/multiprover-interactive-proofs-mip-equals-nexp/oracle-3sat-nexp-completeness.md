# $\mathrm{NEXP}$-completeness of Oracle 3-SAT

Oracle 3-SAT—deciding whether a polynomial-size 3-CNF predicate $\psi(z, i_1, i_2, i_3, b_1, b_2, b_3)$ admits a Boolean oracle $A : \{0,1\}^m \to \{0,1\}$ satisfying every tuple—is $\mathrm{NEXP}$-complete.

## Statement

An instance of *Oracle 3-SAT* is a $3$-CNF formula $\Phi$ on $r + 3m + 3$ variables specifying a predicate $\psi(z, i_1, i_2, i_3, b_1, b_2, b_3)$ of polynomial size in $n$ (where $z \in \{0,1\}^r$ indexes clauses, $i_1, i_2, i_3 \in \{0,1\}^m$ index variables, and $b_1, b_2, b_3 \in \{0,1\}$ are Boolean values). The instance is satisfiable if there exists a Boolean oracle $A : \{0,1\}^m \to \{0,1\}$ such that for all $z \in \{0,1\}^r$ and $i_1, i_2, i_3 \in \{0,1\}^m$,

$$
\psi\bigl(z, i_1, i_2, i_3, A(i_1), A(i_2), A(i_3)\bigr) = 1.
$$

Oracle 3-SAT is $\mathrm{NEXP}$-complete under polynomial-time many-one reductions.

## Proof

Membership in $\mathrm{NEXP}$ follows by guessing the truth table of $A$ (of size $2^m$) and checking $\psi$ over all $2^{r + 3m}$ tuples. Hardness follows from the $\mathrm{NEXP}$-completeness of Succinct 3-SAT (whose Cook–Levin tableau of an $O(2^{n^c})$-time nondeterministic Turing machine has local $3$-cell transition consistency checks indexed by binary time-space coordinates $z$): each succinct clause generator circuit is converted into the polynomial-size predicate $\psi$ using Tseitin auxiliary variables encoded inside $A$.

## Depends on

- [Succinct 3SAT is NEXP-complete](../../../completeness-other-classes/succinct-3sat/succinct-three-sat-nexp-complete.md)
- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

- [Succinct 3SAT is NEXP-complete](../../../completeness-other-classes/succinct-3sat/succinct-three-sat-nexp-complete.md)
- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)

## Sources

- L. Babai, L. Fortnow, and C. Lund, "Non-deterministic exponential time has two-prover interactive protocols", *Computational Complexity* 1(1):3–40, 1991, Section 4, Proposition 4.1, [https://doi.org/10.1007/BF01200056](https://doi.org/10.1007/BF01200056).
