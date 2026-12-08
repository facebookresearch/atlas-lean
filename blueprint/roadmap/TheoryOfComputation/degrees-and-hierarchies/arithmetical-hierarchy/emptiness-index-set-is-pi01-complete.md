# The emptiness index set is Π⁰₁-complete

The set of indices of programs that halt on no input is $\Pi^0_1$-complete under many-one reductions.

Fix the standard numbering $(\varphi_e)_{e\in\mathbb N}$ of codes of the partial computable functions, as on the linked definition pages (the notes use their own fixed universal numbering, and the results do not depend on the choice, by Theorem 12.1 (Rogers) of the notes) and write $W_e=\mathrm{dom}(\varphi_e)$. A set $B\subseteq\mathbb N$ *many-one reduces* to $A$, written $B\le_m A$, if some total computable $f$ satisfies $x\in B\iff f(x)\in A$ for all $x$. For a class $\Gamma$ of the [arithmetical hierarchy](is-pi.md), $A$ is *$\Gamma$-m-complete* if $A\in\Gamma$ and $B\le_m A$ for every $B\in\Gamma$.

**Theorem.** The [emptiness index set](../../computability/emptiness-and-equivalence-problems-for-programs/empty-code.md)

$$
\mathrm{EMP}=\{e\in\mathbb N : W_e=\emptyset\}
$$

is $\Pi^0_1$-m-complete (Proposition 40.1 of the notes).

## Depends on

- [The arithmetical class $\Pi_n$](is-pi.md)
- [Codes with empty domain](../../computability/emptiness-and-equivalence-problems-for-programs/empty-code.md)
- [Co-recognizability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Parametrized s-m-n theorem](../../computability/exists-computable-code.md)
- [Emptiness is co-recognizable](../../computability/emptiness-and-equivalence-problems-for-programs/tm2-co-recognizable-empty.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Section 40 ("EMP, TOT, FIN, and REC"), Proposition 40.1 and its proof.
- Hartley Rogers Jr., *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967 (reprinted by MIT Press, 1987), the standard reference for index sets in the arithmetical hierarchy; not read, cited beside the notes above.
