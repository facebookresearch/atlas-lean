# Eliminating refuted candidates

Start with the entire finite candidate set $C$. At an active set $A$, refute $a\in A$ if some entry state violates $a$, or if a guarded body step starts in $J_A$ and ends in a state violating $a$. Remove the set of refuted candidates, then repeat. Stop when this set is empty. This is the exact-check version: each refutation has a violating entry state or guarded step. An implementation may also drop a candidate because its checker could not verify it. This can yield a smaller set; the greatest-subset theorem assumes exact checks. Every nonterminal round removes at least one member, so there are at most $|C|$ strictly decreasing rounds, followed by the fixed-point check.

## Depends on

- [Inductiveness of a candidate conjunction](candidate-conjunction.md)

## Proof depends on

The iteration bound counts removals of distinct members of the original finite set, not solver calls.

## Sources

- Işıl Dillig, [*Invariant Inference: Part II*](https://www.cs.utexas.edu/~isil/cs389L/houdini-6up.pdf), UT Austin CS 389L, slides 6–8, the checking algorithm and termination bound.
- Cormac Flanagan and K. Rustan M. Leino, [*Houdini, an Annotation Assistant for ESC/Java*](https://users.soe.ucsc.edu/~cormac/papers/fme01.pdf), FME 2001, §2 (candidate elimination, not a completeness claim about the implementation).
