# Paths with a constant cylinder diagonal

For a Sullivan cylinder $q:C\to M$, define the cochain algebras

$$
F=C\times_M C,\qquad
P_q=\{\gamma\in C[t,dt]:(q\otimes\mathrm{id})(\gamma)\text{ is a constant polynomial in }M\}.
$$

The endpoint map $u:P_q\to F$ sends $\gamma$ to $(e_0\gamma,e_1\gamma)$. It is degreewise surjective. The map $M\to F$ is $(i_0,i_1)$, and their common base map lifts to $P_q$ by constant base paths.

## Proof sketch

The pullback and constant-diagonal equations are preserved by product, unit and differential. Thus they define these cochain algebras and the endpoint cochain map. If $q(c_0)=q(c_1)$, then $c_0(1-t)+c_1t$ belongs to $P_q$ and has those endpoint values, proving degreewise surjectivity. The two cylinder endpoint maps have the same diagonal and agree on the base, which gives the last assertions.

## Depends on

- [An algebraic cylinder for a positive free extension](../cylinders-and-contractible-pairs/sullivan-algebraic-cylinder.md)
- [Polynomial paths in a cochain algebra](polynomial-path-cochain-algebra.md)
- [Integer-graded commutative cochain algebras](../algebra-and-generators/integer-graded-commutative-cochain-algebra.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Proposition 3.2/Definition 3.1 pp283–284 and polynomial path description p283; explicit constant-diagonal pullback used for comparison.
