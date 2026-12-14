# The double dual of an isogeny

The dual of the dual of an isogeny is the isogeny itself.

Let $E$, $E'$, $E''$ be elliptic curves over a field $k$, and use the convention that the dual of the zero isogeny is zero. For an isogeny $\varphi\colon E\to E'$ with [dual](dual-isogeny.md) $\hat\varphi$,

$$
\hat{\hat\varphi}=\varphi .
$$

## Proof sketch

For $\varphi=0$ this is $\hat{\hat0}=0$. Otherwise $\varphi\circ\hat\varphi=[\deg\varphi]$ and $\deg\hat\varphi=\deg\varphi$, so $\varphi$ is the dual of $\hat\varphi$ by uniqueness of the dual.

## Depends on

- [Existence and uniqueness of the dual isogeny](dual-isogeny.md)

## Sources

- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf) (numbering of the extended version), Theorem 9.6.27, items 1 and 4.
- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021, [Lecture 6: Torsion subgroups and endomorphism rings](https://math.mit.edu/classes/18.783/2021/LectureNotes6.pdf), Lemma 6.10 with its proof.
- Luca De Feo, "Mathematics of Isogeny Based Cryptography", lecture notes, arXiv:1711.04062v1 (2017), Theorem 26, item 5.
