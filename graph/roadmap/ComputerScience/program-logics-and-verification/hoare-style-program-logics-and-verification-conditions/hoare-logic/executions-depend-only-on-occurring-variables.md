# Executions depend only on the variables that occur

A terminating execution changes only the assigned variables, and two stores that agree on the variables of a program lead to final stores that agree on them.

**Setting.** Let $L$ be a first-order language, $M$ an $L$-structure and $C$ a while program over $L$ with variables in $\mathrm{Var}$. The relation $\langle C,s\rangle\Downarrow t$ and the variables that occur in $C$ are those of [executions of while programs over a structure](executions-of-while-programs-over-a-structure.md). Let $X\subseteq\mathrm{Var}$ contain every variable that occurs in $C$.

**Lemma.**

1. If $\langle C,s\rangle\Downarrow t$, then $t(x)=s(x)$ for every variable $x$ that is not the target of an assignment in $C$, in particular for every $x\notin X$.
2. If $\langle C,s\rangle\Downarrow t$ and $s'$ is a store with $s'(x)=s(x)$ for every $x\in X$, then there is a store $t'$ with $\langle C,s'\rangle\Downarrow t'$ and $t'(x)=t(x)$ for every $x\in X$.

## Depends on

- [Executions of while programs over a first-order structure](executions-of-while-programs-over-a-structure.md)

## Proof depends on

- [Executions of while programs over a first-order structure](executions-of-while-programs-over-a-structure.md)

## Expansion

- Part 1, by induction on the execution.
- The values of a term and of a formula in a store depend only on the values of the variables that occur in the term or occur free in the formula.
- Part 2, by induction on the execution, for a fixed set $X$ and all stores $s'$.

## Sources

- S. A. Cook, "Soundness and completeness of an axiom system for program verification", *SIAM Journal on Computing* 7(1):70–90, 1978, <http://www.cs.utoronto.ca/~sacook/homepage/soundness.pdf>: Section 5, Lemma 3, with the identity as the substitution of actual for formal parameters. For a statement without procedure calls it says that two states which agree on the values of the program's variables are taken to final states that agree on them. This is part 2; part 1 is derived here.
