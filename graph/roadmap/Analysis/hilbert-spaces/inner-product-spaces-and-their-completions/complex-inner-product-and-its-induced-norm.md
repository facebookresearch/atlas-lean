# Complex inner product and its induced norm

On a complex vector space $V$, an inner product is a map $B:V\times V\to\mathbb C$ with the following properties:

- It is additive in each input. For $z\in\mathbb C$ and $x,y\in V$, one has $B(zx,y)=\overline z B(x,y)$ and $B(x,zy)=zB(x,y)$.
- Interchanging the inputs gives the complex conjugate: $B(y,x)=\overline{B(x,y)}$.
- For $x\ne0$, the diagonal value $B(x,x)$ is a positive real number.

The norm induced by $B$ is $x\mapsto\sqrt{B(x,x)}$.

## Depends on

- [Module over a semiring](../../../Algebra/modules/module.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Normed vector space](../../banach-spaces/normed-spaces/normed-space.md)
- [Real square root](../../special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=33), 2nd ed., AMS Graduate Studies in Mathematics 157, §0.3, p. 21, (0.36)–(0.37) and the conditions between them.
