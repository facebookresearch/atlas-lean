# The index set of computable c.e. sets is Σ⁰₃-complete

Deciding whether the recursively enumerable set enumerated by a given program is in fact computable is $\Sigma^0_3$-complete under many-one reductions.

Fix the standard numbering $(\varphi_e)_{e\in\mathbb N}$ of codes of the partial computable functions, as on the linked definition pages (the notes use their own fixed universal numbering, and the results do not depend on the choice, by Theorem 12.1 (Rogers) of the notes), write $W_e=\mathrm{dom}(\varphi_e)$, and use many-one reductions $\le_m$ and $\Gamma$-m-completeness as on the page on the [emptiness index set](emptiness-index-set-is-pi01-complete.md).

**Theorem.** The set

$$
\mathrm{REC}=\{e\in\mathbb N : W_e\text{ is computable}\}
$$

is $\Sigma^0_3$-m-complete (Proposition 40.4 of the notes).

## Depends on

- [The arithmetical class $\Sigma_n$](is-sigma.md)

## Proof depends on

- [Parametrized s-m-n theorem](../../computability/exists-computable-code.md)
- [The cofiniteness index set is Σ⁰₃-complete](cofiniteness-index-set-is-sigma03-complete.md)
- [The halting set](../turing-reducibility/halting-set.md)
- [The halting set is not Turing reducible to a decidable set](../turing-reducibility/not-turing-reducible-halting.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Section 40 ("EMP, TOT, FIN, and REC"), Proposition 40.4 and its proof, which modifies the proof of Proposition 40.3.
- Hartley Rogers Jr., *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967 (reprinted by MIT Press, 1987), the standard reference for index sets in the arithmetical hierarchy; not read, cited beside the notes above.
