# The dual of a composite isogeny

Taking duals reverses the order of composition.

Let $E$, $E'$, $E''$ be elliptic curves over a field $k$, and use the convention that the dual of the zero isogeny is zero. For isogenies $\varphi\colon E\to E'$ and $\chi\colon E'\to E''$ with [duals](dual-isogeny.md) $\hat\varphi$ and $\hat\chi$,

$$
\widehat{\chi\circ\varphi}=\hat\varphi\circ\hat\chi .
$$

## Proof sketch

If $\varphi=0$ or $\chi=0$ then $\chi\circ\varphi=0$ and both sides are $0$ by the convention $\hat0=0$. Otherwise $(\hat\varphi\circ\hat\chi)\circ(\chi\circ\varphi)=\hat\varphi\circ[\deg\chi]\circ\varphi=[\deg\chi\deg\varphi]$, and $\deg(\chi\circ\varphi)=\deg\chi\deg\varphi$, so uniqueness of the dual gives the claim.

## Depends on

- [Existence and uniqueness of the dual isogeny](dual-isogeny.md)

## Proof depends on

- [Degrees of isogenies multiply under composition](degree-is-multiplicative.md)

## Sources

- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf) (numbering of the extended version), Theorem 9.6.27, item 2.
- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021, [Lecture 6: Torsion subgroups and endomorphism rings](https://math.mit.edu/classes/18.783/2021/LectureNotes6.pdf), Lemma 6.12 with its proof.
- Luca De Feo, "Mathematics of Isogeny Based Cryptography", lecture notes, arXiv:1711.04062v1 (2017), Theorem 26, item 2.
