# The dual of a sum of isogenies

Taking duals is additive.

Let $E$, $E'$, $E''$ be elliptic curves over a field $k$, and use the convention that the dual of the zero isogeny is zero. For isogenies $\varphi,\psi\colon E\to E'$ with [duals](dual-isogeny.md) $\hat\varphi$ and $\hat\psi$,

$$
\widehat{\varphi+\psi}=\hat\varphi+\hat\psi,
$$

where $\varphi+\psi$ is the pointwise sum, again an isogeny.

## Depends on

- [Existence and uniqueness of the dual isogeny](dual-isogeny.md)

## Proof depends on

- [Dual abelian variety](../../abelian-varieties/dual-abelian-variety.md), its item 3, for the additivity of $f\mapsto f^\vee$
- [The principal polarization of an elliptic curve](../principal-polarization-of-an-elliptic-curve.md), its item 2, for the identification of $E$ with $E^\vee$

## Expansion

Sutherland defers it to the Weil pairing, and Galbraith cites Silverman, Theorem III.6.2. Through $\operatorname{Pic}^0$: with $\alpha_E\colon E(\bar k)\to\operatorname{Pic}^0(E_{\bar k})$, $P\mapsto[P]-[O]$, the dual is $\hat\varphi=\alpha_E^{-1}\circ\varphi^*\circ\alpha_{E'}$, with $\varphi^*$ the pull-back of divisor classes (Galbraith, proof of Theorem 9.6.21, in the form given in his errata). The page on the principal polarization identifies each elliptic curve with its dual abelian variety by $P\mapsto$ class of $(-P)-(O)$, which is $-\alpha_E$; the two signs cancel in $\alpha_E^{-1}\circ\varphi^*\circ\alpha_{E'}$, since $\varphi^*$ is a homomorphism, so $\hat\varphi$ corresponds to the dual homomorphism $\varphi^\vee$, which on points is pull-back of line bundles. Additivity of $f\mapsto f^\vee$ on the dual-abelian-variety page then gives the claim. A good expansion adds a page for the formula $\hat\varphi=\alpha_E^{-1}\circ\varphi^*\circ\alpha_{E'}$ and one for the group structure of the set of isogenies under pointwise addition.

## Sources

- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf) (numbering of the extended version), Theorem 9.6.21 and its proof, and Theorem 9.6.27, item 3, which refers to Silverman, *The Arithmetic of Elliptic Curves*, Theorem III.6.2.
- Steven D. Galbraith, [errata to *Mathematics of Public Key Cryptography*](https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html), entry for the proof of Theorem 9.6.21.
- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021, [Lecture 6: Torsion subgroups and endomorphism rings](https://math.mit.edu/classes/18.783/2021/LectureNotes6.pdf), Lemma 6.11 (its proof deferred to the Weil pairing).
- Luca De Feo, "Mathematics of Isogeny Based Cryptography", lecture notes, arXiv:1711.04062v1 (2017), Theorem 26, item 3.
