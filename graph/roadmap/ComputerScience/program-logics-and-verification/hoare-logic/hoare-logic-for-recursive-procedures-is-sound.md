# Hoare logic for recursive procedures is sound and relatively complete

Fix a type $S$ of program states and a body for one parameterless recursive procedure.
Use the commands, big-step semantics and rules of [Soundness of the recursion rule](soundness-of-the-recursion-rule.md).
An atomic action can have any set of successors at each state, including the empty set or an infinite set.
In particular there is no bound on nondeterminism.

For an auxiliary type $A$, assertions are arbitrary predicates on $A \times S$.
This formulation allows either type to be empty. A triple $\{P\}\,c\,\{Q\}$ is valid if, for every auxiliary value
$z \in A$ and states $s,t \in S$, whenever $P(z,s)$ holds and command $c$ can terminate in $t$ from $s$,
then $Q(z,t)$ holds. This is partial correctness. The calculus (see [Derivable](derivable-3.md)) uses
Nipkow's consequence rule for adaptation of the auxiliary value, with no separate invariance or substitution rules.

- **Soundness.** For any $A$, every triple derivable in the empty context is valid.
- **Completeness for semantic assertions.** When $A=S$, every valid triple is derivable in the empty context.

## Remarks

The source's claims beyond the statement above.

Nipkow (§3, pp. 6–7 of the author's copy) defines the most general triple $\mathrm{MGT}(c)$ by the precondition
$z=s$ and the postcondition that $c$ can terminate in $t$ from $z$. The MGT-lemma says that any context deriving
$\mathrm{MGT}(\mathbf{call})$ derives $\mathrm{MGT}(c)$ for every command $c$.

## Sources

- T. Nipkow, [*Hoare Logics for Recursive Procedures and Unbounded Nondeterminism*](https://www21.in.tum.de/~nipkow/pubs/csl02.pdf), author's copy, §1.1 (adaptation), §2 (commands and executions) and §3, pp. 5–7 (consequence, soundness, most general triples and completeness). [CSL 2002 proceedings edition](https://doi.org/10.1007/3-540-45793-3_8), LNCS 2471, Springer, 2002, pp. 103–119 (not read; unverified).
- Background: C. A. R. Hoare, [*Procedures and parameters: An axiomatic approach*](https://doi.org/10.1007/bfb0059696), *Symposium on Semantics of Algorithmic Languages*, LNM 188, Springer, 1971 (not read; unverified).
- Background: K. R. Apt, F. S. de Boer and E.-R. Olderog, [*Verification of Sequential and Concurrent Programs*](https://doi.org/10.1007/978-1-84882-745-5), 3rd ed., Springer, 2009 (not read; unverified).
