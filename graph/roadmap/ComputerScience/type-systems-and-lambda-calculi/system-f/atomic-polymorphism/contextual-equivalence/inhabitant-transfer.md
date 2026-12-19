# An inhabitant gives a term in the left summand

Let $A$ be a type of atomic System F extended by a type constant $\clubsuit$ and a term constant $\star:\clubsuit$. Let $Y$ be fresh for $A$. If $\vdash t:A$ in this extension for some term $t$, then in **unextended** atomic System F there is a term $s$ with

$$
 \vdash s:Y\to A[Y/\clubsuit].
$$

Both judgments have empty term context. The new type variable $Y$ is a parameter of the conclusion; the result does not assert that $A$ itself is inhabited in the unextended calculus.

## Depends on

- [The argument type associated with pointed inhabitation](pointed-argument.md)

## Proof depends on

- [Typing in atomic System F](atomic-typing.md)

## Sources

- P. Pistone and L. Tranchini, [“What’s Decidable About (Atomic) Polymorphism?”](https://doi.org/10.4230/LIPIcs.FSCD.2021.27), FSCD 2021, §6, p. 27:13, construction of the witness $t^*$ for the left injection, immediately before equation (3).
