# Composition, sum and double-dual rules for dual isogenies

Taking duals reverses composition, is additive, is an involution, and fixes the multiplication maps.

Let $E$, $E'$, $E''$ be elliptic curves over a field $k$, and use the convention that the dual of the zero isogeny is zero. For isogenies $\varphi,\psi\colon E\to E'$ and $\chi\colon E'\to E''$, with [duals](dual-isogeny.md) $\hat\varphi$, $\hat\psi$, $\hat\chi$:

1. $\widehat{\chi\circ\varphi}=\hat\varphi\circ\hat\chi$;
2. $\widehat{\varphi+\psi}=\hat\varphi+\hat\psi$, where $\varphi+\psi$ is the pointwise sum, again an isogeny;
3. $\hat{\hat\varphi}=\varphi$;
4. $\widehat{[m]}=[m]$ for every integer $m$.

## Depends on

- [Isogeny of elliptic curves](isogeny-of-elliptic-curves.md), for isogenies as homomorphisms on geometric points, the zero isogeny and the maps $[m]$
- [Existence and uniqueness of the dual isogeny](dual-isogeny.md)
- [The isogenies between two elliptic curves form an abelian group](../group-of-isogenies.md), for the sum $\varphi+\psi$

## Proof depends on

- [Degrees of isogenies multiply under composition](degree-is-multiplicative.md)
- [Multiplication by m has degree m squared](degree-of-multiplication-by-m.md)
- [The dual isogeny is pull-back of divisor classes](../dual-isogeny-on-divisor-classes.md), for $\hat\varphi$ on geometric points
- [Dual abelian variety](../../../abelian-varieties/rigidity-line-bundles-and-duality/dual-abelian-variety.md), its item 3, for the additivity of $f\mapsto f^\vee$
- [The principal polarization of an elliptic curve](../../principal-polarization-of-an-elliptic-curve.md), its item 2, for the identification of $E$ with $E^\vee$

## Sources

- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf) (numbering of the extended version), Lemma 9.6.6, Theorem 9.6.21 and its proof, Theorem 9.6.27, items 2–4, and Corollary 9.6.28.
- Steven D. Galbraith, [errata to *Mathematics of Public Key Cryptography*](https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html), entry for the proof of Theorem 9.6.21.
- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021, [Lecture 6: Torsion subgroups and endomorphism rings](https://math.mit.edu/classes/18.783/2021/LectureNotes6.pdf), Lemmas 6.10, 6.11 and 6.12.
- Luca De Feo, "Mathematics of Isogeny Based Cryptography", lecture notes, arXiv:1711.04062v1 (2017), Theorem 26, items 2, 3 and 5.
