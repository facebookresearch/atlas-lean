# Equivalence of weak and strong signed-circuit elimination

On a finite ground set, weak and strong signed-circuit elimination are equivalent for any family satisfying (C0)–(C2), and the supports of the signed circuits are the circuits of a unique underlying finite matroid.

Let $E$ be a finite set and let $\mathcal{C} \subseteq \{+, -, 0\}^E$ satisfy the [signed-circuit axioms](signed-circuit-axioms.md) (C0), (C1), and (C2).

1. $\mathcal{C}$ satisfies weak signed-circuit elimination (C3) if and only if $\mathcal{C}$ satisfies strong signed-circuit elimination (C3').
2. Whenever (C0)–(C3) hold, the family of supports $\underline{\mathcal{C}} = \{\underline{X} : X \in \mathcal{C}\}$ satisfies the unoriented circuit axioms and therefore defines a unique finite [matroid](../representability-of-matroids/matroids-given-by-rank-functions.md) $\underline{M}$ on $E$, called the **underlying matroid** of $M = (E, \mathcal{C})$, with a two-to-one correspondence $\pm X \mapsto \underline{X}$ between signed circuits and unoriented circuits.

The finiteness of $E$ is essential in the inductive proof of (C3) $\implies$ (C3').

## Depends on

- [Signed-circuit axioms for finite oriented matroids](signed-circuit-axioms.md)
- [Matroids](../representability-of-matroids/matroids-given-by-rank-functions.md)

## Proof depends on

- [Signed-circuit axioms for finite oriented matroids](signed-circuit-axioms.md)
- [Matroids](../representability-of-matroids/matroids-given-by-rank-functions.md)

## Sources

- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §3.2, Proposition 3.2.4 and Theorem 3.2.5, <https://doi.org/10.1017/CBO9780511586507>.
- Robert G. Bland and Michel Las Vergnas, "Orientability of matroids", *Journal of Combinatorial Theory, Series B* 24(1) (1978), 94–123, Theorem 2.2, <https://doi.org/10.1016/0095-8956(78)90080-1>.
