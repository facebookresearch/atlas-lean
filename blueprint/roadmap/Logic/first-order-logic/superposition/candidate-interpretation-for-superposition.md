# The candidate ground rewrite interpretation for superposition

Let $N$ be a set of universally closed equality clauses, not containing the empty clause. Fix the signature with a constant and the ground term and clause orderings of the ordered calculus. Let $G_\Sigma(N)$ contain every ground substitution instance of every clause of $N$. For $C$ in this set, build its contribution $E_C$ by well-founded recursion on strictly smaller ground clauses. Write $R_C$ for the union of all $E_D$ with $D\prec_C C$. Ground truth in a set of rules means truth in its ground quotient: an equation is true if its two classes agree, a disequality if they differ, and a clause if one of its literals is true.

Set $E_C=\{s\to t\}$ exactly when $C$ can be written as $C'\vee s\approx t$ such that:

1. this occurrence of the positive equality is strictly maximal in $C$;
2. $s\succ t$;
3. $C$ is false in $R_C$;
4. $C'$ is false in $R_C\cup\{s\to t\}$; and
5. $s$ is irreducible by $R_C$.

Otherwise set $E_C=\varnothing$. The candidate is the ground quotient for the union $R_\infty$ of these contributions over all $C\in G_\Sigma(N)$. This defines the candidate; satisfaction of all clauses of $N$ is a separate theorem with additional hypotheses.

## Depends on

- [Ground term, literal and clause orderings](superposition-calculus.md)
- [Quotient interpreting a set of ground equations](ground-equational-quotient.md)
- [One-step rewriting and irreducibility](../automated-deduction/term-rewriting-systems.md)

## Proof depends on

- [Well-foundedness of the multiset extension, used twice for recursion on clauses](../term-rewriting/termination/the-multiset-extension-preserves-well-foundedness.md)

## Sources

- U. Waldmann, [*Automated Reasoning II*](https://rg1-teaching.mpi-inf.mpg.de/autrea2-ss24/notes-current.pdf), summer term 2024, §3.3, p. 53 (ground truth), §3.4, p. 54 (construction, conditions (a)–(f) and the union of rule contributions).
