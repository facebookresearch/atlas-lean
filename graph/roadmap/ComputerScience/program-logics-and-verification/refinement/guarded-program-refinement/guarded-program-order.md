# Refinement of guarded programs

Fix Dijkstra's guarded-command language on a state space $\Sigma$, with $\mathbf{skip}$ and assignments as basic statements.
A program is a nonempty statement list, allowing both guarded alternatives and guarded repetitions.
For a program $c$ and a postcondition $R\subseteq\Sigma$, write $W_c(R)=\mathrm{wp}(c,R)$ for its total-correctness weakest precondition:
from these initial states every execution terminates normally in $R$, regardless of the enabled branches chosen.

Compare programs and whole-state specification statements on the same $\Sigma$, using $W_{[P,Q]}(R)=[P,Q]\,(R)$
for the specification with precondition $P\subseteq\Sigma$ and postcondition $Q\subseteq\Sigma$.
For any two of these commands $a,b$, say that **$b$ refines $a$**, written $a\sqsubseteq b$, when

$$
W_a(R)\subseteq W_b(R) \qquad \text{for every }R\subseteq\Sigma.
$$

## Depends on

- [Guarded commands](../../hoare-style-program-logics-and-verification-conditions/hoare-logic-metatheory/guarded-commands-and-weakest-preconditions/guarded-commands.md)
- [Weakest preconditions of guarded commands](../../hoare-style-program-logics-and-verification-conditions/hoare-logic-metatheory/guarded-commands-and-weakest-preconditions/weakest-preconditions-of-guarded-commands.md)
- [Monotone predicate transformers](monotone-predicate-transformers.md)
- [Whole-state specification statements](whole-state-specifications.md)

## Proof depends on

None.

## Sources

- E. W. Dijkstra, *Guarded commands, non-determinacy and formal derivation of programs*, [author's manuscript EWD472](https://www.cs.utexas.edu/~EWD/ewd04xx/EWD472.PDF), §§2 and 3.1–3.3, manuscript pp. 1–8, for the language and its total-correctness semantics. Journal edition, *Communications of the ACM* 18(8), 1975, pp. 453–457 (not read; unverified).
- C. Morgan, [*Programming from Specifications*](https://www.cs.ox.ac.uk/publications/books/PfS/), second edition, 1998 web text, §23.2, p. 250 (meaning of weakest preconditions), and §§23.3.2–23.3.3, Definitions 23.2 and 23.3, pp. 251–252 (specifications and comparison of commands).
- C. Morgan, *The specification statement*, *ACM Transactions on Programming Languages and Systems* 10(3), 1988, pp. 403–419 (not read; unverified); read in the reprint in C. Morgan, K. Robinson and P. Gardiner, [*On the Refinement Calculus*](http://www.cs.ox.ac.uk/files/3391/PRG70.pdf), Technical Monograph PRG-70, Oxford University Computing Laboratory, 1988, §3, Definition 6, p. 13, for the refinement order between programs and specification statements.
