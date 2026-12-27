# Reduction of true-guarded assignments

Apt's reduction rule allows the removal of selected atomic wrappers after auxiliary assignments have been deleted.

Let $S$ be a program with interleaved parallel components, $p,q$ assertions, and $A$ a set of auxiliary variables of $S$. Each occurrence of a variable of $A$ must be inside an assignment to a variable of $A$, and no variable of $A$ may occur free in either $p$ or $q$.

First delete the assignments to variables in $A$. In the result choose any subset of occurrences of

$$
\mathbf{await}\ \mathrm{true}\ \mathbf{then}\ y:=t\ \mathbf{end}
$$

and replace each chosen occurrence by $y:=t$. Write $T$ for the resulting program. The reduction rule infers a derivation of $\{p\}\,T\,\{q\}$ from a derivation of $\{p\}\,S\,\{q\}$. The second operation applies only to a single assignment with constant true guard; it is not part of the deletion map $S\mapsto S_A$.

## Depends on

- [Auxiliary variables of a parallel program](auxiliary-variables-of-a-parallel-program.md)
- [Defining equations of auxiliary-assignment deletion `S_A`](auxiliary-deletion-spec.md)

## Proof depends on

None.

## Sources

- K. R. Apt, [*Recursive Assertions and Parallel Programs*](https://ir.cwi.nl/pub/10270/10270D.pdf), Acta Informatica 15 (1981), 219–232, §2, pp. 220–222, reduction rule on p. 222.
