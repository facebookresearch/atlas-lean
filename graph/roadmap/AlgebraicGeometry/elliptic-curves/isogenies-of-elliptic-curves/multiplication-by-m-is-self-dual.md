# Multiplication by m is self-dual

The dual of multiplication by an integer $m$ on an elliptic curve is multiplication by $m$.

Let $E$ be an elliptic curve over a field $k$, and use the convention that the dual of the zero isogeny is zero. For every integer $m$, the [dual](dual-isogeny.md) of $[m]\colon E\to E$ is $\widehat{[m]}=[m]$.

## Proof sketch

For $m=0$ this is $\hat0=0$. Otherwise $[m]\circ[m]=[m^2]=[\deg[m]]$, so $[m]$ is the dual of $[m]$ by uniqueness of the dual.

## Depends on

- [Existence and uniqueness of the dual isogeny](dual-isogeny.md)

## Proof depends on

- [Multiplication by m has degree m squared](degree-of-multiplication-by-m.md)

## Sources

- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf) (numbering of the extended version), Corollary 9.6.28.
- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021, [Lecture 6: Torsion subgroups and endomorphism rings](https://math.mit.edu/classes/18.783/2021/LectureNotes6.pdf), Lemma 6.10 with its proof.
