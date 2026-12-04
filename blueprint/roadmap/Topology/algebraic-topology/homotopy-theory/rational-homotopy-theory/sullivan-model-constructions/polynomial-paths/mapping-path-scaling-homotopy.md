# Scaling an algebraic mapping path

The mapping-path algebra $E_r$ has a polynomial homotopy from $j\pi$ to its identity. In the additional polynomial interval parameter $s$, it sends

$$
(a',\gamma(t,dt))\longmapsto(a',\gamma(st,s\,dt+t\,ds)).
$$

Consequently, after precomposing with any positive Sullivan source, $j\pi$ and the identity give Sullivan homotopic maps. Constant compatible base maps are fixed by this homotopy.

## Proof sketch

The substitution sends $dt$ to $d(st)$, so it is a cochain-algebra substitution. At $t=0$ its second component is $r(a')$ independently of $s$, preserving the mapping-path pullback equation. Expanding the finite polynomial in $s,ds$ shows that every coefficient pair belongs to $E_r$; it therefore defines an element of $E_r[s,ds]$. Evaluation at $s=0$ gives $j\pi$ and at $s=1$ gives the identity. Polynomial paths give Sullivan homotopies for the stated sources, and a constant base path remains constant under the substitution.

## Depends on

- [The mapping-path factorization of an algebra map](cochain-algebra-mapping-path-factorization.md)
- [Polynomial paths in a cochain algebra](polynomial-path-cochain-algebra.md)

## Proof depends on

- [A polynomial path gives a Sullivan homotopy](polynomial-path-to-sullivan-homotopy.md)
- [Maps from a free graded-commutative algebra](../algebra-and-generators/free-graded-algebra-map-extension.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §3 p283, polynomial path homotopy; explicit scaling substitution and Definition 3.1 pp283–284.
