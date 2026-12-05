# Integer-graded commutative cochain algebras

An integer-graded commutative rational cochain algebra is a unital rational differential graded algebra $A=\bigoplus_{n\in\mathbb Z}A^n$, with differential of degree $+1$, whose homogeneous products satisfy $ab=(-1)^{|a||b|}ba$. Thus $d^2=0$ and $d(ab)=da\,b+(-1)^{|a|}a\,db$. Nonnegative concentration is the additional condition $A^n=0$ for $n<0$; it is not assumed in the integer-graded definition.

## Proof sketch

The underlying differential graded algebra supplies its unit, associative product, rational linear differential and Leibniz equation. Impose the displayed graded-commutativity condition. It is a property of that same algebra object, so it adds no new choice of multiplication or differential. The nonnegative algebras used for Sullivan sources have this property and the stated concentration.

## Depends on

- [DGAlgebras](../../../../../../Algebra/not-yet-classified/dgalgebra.md)
- [Cochain complexes](../../../../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §1 footnote6 p277, graded commutativity and characteristic-zero ground field; §3 p283, arbitrary receiving differential algebra.
