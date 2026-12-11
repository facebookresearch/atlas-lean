# Divisible component degrees force compositional factors

Suppose $a,b,c,d\in K[X]$ are nonconstant and $a\circ b=c\circ d=f$, over an algebraically closed field $K$ of characteristic zero or of characteristic $p>0$ not dividing $\deg f$.

- If $\deg c$ divides $\deg a$, then $a=c\circ A$ for some $A\in K[X]$.
- If $\deg d$ divides $\deg b$, then $b=B\circ d$ for some $B\in K[X]$.
- If $\deg a=\deg c$, there is a degree-one $L\in K[X]$ for which $a=c\circ L$ and $b=L^{-1}\circ d$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closure-existence.md)
- [Substitution of one univariate polynomial into another](composition.md)
- [Natural degree is multiplicative under polynomial composition](degree.md)
- [Equivalence of decompositions by intermediate affine changes](affine-equivalence.md)

## Proof depends on

- [Common outer and inner components of a composition equality](common-components.md)
- [Natural degree is multiplicative under polynomial composition](degree.md)

## Expansion

The integer divisibility and gcd identities, and inversion of a degree-one polynomial, are still needed locally.

## Sources

- Michael E. Zieve and Peter Müller, [*On Ritt’s polynomial decomposition theorems*](https://arxiv.org/pdf/0807.3578v1), arXiv:0807.3578v1, §2.2, Corollary 2.9(1)–(3), p. 8. For the stated algebraically closed fields beyond the complex case, see §5.2, p. 31.
