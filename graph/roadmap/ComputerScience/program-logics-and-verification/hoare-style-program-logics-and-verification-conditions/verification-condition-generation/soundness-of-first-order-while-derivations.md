# Soundness of first-order Hoare derivations for while programs

Let $L_2$ be a first-order assertion language extending the first-order language $L_1$ of program expressions, allowing $L_1=L_2$. Let $I$ interpret $L_2$ on a nonempty domain with total functions and predicates. Suppose a proof system $T$ for $L_2$ is sound relative to $I$: every formula provable in $T$ is true in $I$ under every assignment to its free variables.

For any assertions $P,Q$ and while program $A$, if $P\{A\}Q$ is derivable over $T$ in Cook's while fragment, then it is true in $I$. That is, every terminating run of $A$ starting in a state satisfying $P$ ends in a state satisfying $Q$. This is partial correctness, not a guarantee of termination.

## Depends on

- [Truth of a first-order Hoare triple for a while program](truth-of-first-order-while-triples.md)
- [Cook's derivations for the while fragment](cook-while-derivations.md)

## Proof depends on

- [Validity of Cook's axioms and rules for while programs](validity-of-cook-while-rules.md)

## Sources

- S. A. Cook, [*Soundness and completeness of an axiom system for program verification*](https://www.cs.utoronto.ca/~sacook/homepage/soundness.pdf), *SIAM Journal on Computing* 7(1), 1978, §5, p. 79, Corollary to Theorem 1, here for derivations using items 3–7 and 11 of §4.
