# Order and arity of finitary RML types

The types of finitary RML are generated from $\mathsf{unit}$, $\mathsf{int}$ and $\mathsf{int\ ref}$ by the right-associative function arrow. In the finitary language the integer values form a fixed finite domain, written $\{0,\ldots,N\}$ with $N>0$ in Murawski's presentation. Integer references allow reading and writing integers; neither reference-valued nor function-valued storage is part of this type grammar.

Order and arity are both zero for $\mathsf{unit}$ and $\mathsf{int}$, and both one for $\mathsf{int\ ref}$. For an argument type $A$ and result type $B$, they are given by

$$
\operatorname{ord}(A\to B)=\max\{\operatorname{ord}(A)+1,\operatorname{ord}(B)\},\qquad
\operatorname{ar}(A\to B)=1+\operatorname{ar}(B).
$$

## Depends on

- [Simple types](../../../../type-systems-and-lambda-calculi/simply-typed-lambda-calculus/ty.md)

## Proof depends on

None (recursive definition).

## Sources

- C. Cotton-Barratt, D. Hopkins, A. S. Murawski and C.-H. L. Ong, [“Fragments of ML Decidable by Nested Data Class Memory Automata”](https://doi.org/10.1007/978-3-662-46678-0_16), FoSSaCS 2015, Section 2, “RML”, p. 251.
- A. S. Murawski, [“Functions with local state: Regularity and undecidability”](https://doi.org/10.1016/j.tcs.2004.12.036), *Theoretical Computer Science* 338 (2005), Section 2, type grammar and finite integer domain.
