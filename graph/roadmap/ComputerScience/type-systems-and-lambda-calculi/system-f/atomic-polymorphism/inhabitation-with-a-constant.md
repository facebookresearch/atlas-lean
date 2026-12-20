# Inhabitation in atomic System F with a constant

Extend [atomic System F](atomic-system-f.md) by one new type constant $\clubsuit$ and one term constant $\star:\clubsuit$. In this system, written $\mathrm F_{\mathrm{at}}^{\clubsuit}$, the new type constant is atomic: a universal type can be instantiated with a type variable or with $\clubsuit$.

A type $A$ of this extended language is **inhabited** if there is a term $t$ with $\vdash_{\mathrm{at}}^{\clubsuit}t:A$. The term environment is empty; the constant $\star$ is available without an assumption.

## Depends on

- [Typing in atomic System F](atomic-system-f.md)
- [System F in Church style](../../normalization-and-logical-relations/system-f-in-church-style.md)

## Proof depends on

None. This is a definition.

## Sources

- Paolo Pistone and Luca Tranchini, [What's Decidable About (Atomic) Polymorphism?](https://drops.dagstuhl.de/storage/00lipics/lipics-vol195-fscd2021/LIPIcs.FSCD.2021.27/LIPIcs.FSCD.2021.27.pdf), FSCD 2021, LIPIcs 195, §1, p. 27:2 (inhabitation), §6, p. 27:13 (the two constants), and the substitution of $\clubsuit$ for type variables in the proof of Lemma 21, p. 27:14.
