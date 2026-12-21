# Validity of Cook's axioms and rules for while programs

Let $L_1$ be a first-order language for program expressions and $L_2$ a first-order assertion language extending $L_1$, possibly equal to it. Fix any interpretation $I$ of $L_2$ with nonempty domain and total functions and predicates. For an assertion used as a premise, truth in $I$ means truth of its universal closure: quantify all its free variables universally.

In Cook's while fragment, both the empty compound axiom and the assignment axiom are true in $I$. For each instance of the sequencing, conditional, loop or consequence rule, if all its premises are true in $I$, its conclusion is true in that same interpretation.

## Depends on

- [Truth of a first-order Hoare triple for a while program](truth-of-first-order-while-triples.md)
- [Cook's derivations for the while fragment](cook-while-derivations.md)

## Proof depends on

- [Satisfaction after substitution for free variables](satisfaction-after-free-substitution.md) for the assignment axiom.
- [Truth depends only on the free variables](../../../../Logic/first-order-logic/first-order-syntax/realize-congr.md) when extending an assignment to cover intermediate assertions.

## Expansion

Sequencing and consequence may require fresh registers for variables free only in premise assertions. Prove the following execution lemma for a command $A$ without declarations or procedure calls: if two finite injective register maps both cover and agree on every variable of $A$, and $A$ takes a state $s$ to a final state $s'$ under the first map, then it also takes $s$ to $s'$ under the second, with no restriction on the maps outside $A$.

## Sources

- S. A. Cook, [*Soundness and completeness of an axiom system for program verification*](https://www.cs.utoronto.ca/~sacook/homepage/soundness.pdf), *SIAM Journal on Computing* 7(1), 1978, §5, pp. 78–79, definitions of truth and validity and Theorem 1, for items 3–7 and 11 of §4.
