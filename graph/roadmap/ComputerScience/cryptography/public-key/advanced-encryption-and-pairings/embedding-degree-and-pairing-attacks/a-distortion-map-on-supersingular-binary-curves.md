# A distortion map on the supersingular binary curves

On the supersingular curves $y^2+y=x^3+x+a$ over $\mathbb{F}_2$, an explicit automorphism defined over $\mathbb{F}_{2^4}$ is, for the Weil pairing, a distortion map for every point of odd prime order defined over an odd-degree extension of $\mathbb{F}_2$.

Let $a\in\{0,1\}$, let $E_a:y^2+y=x^3+x+a$ over $\mathbb{F}_2$, and let $\psi(x,y)=(x+s^2,\,y+sx+t)$ with $s\in\mathbb{F}_{2^2}$ and $t\in\mathbb{F}_{2^4}$ satisfying $s^2=s+1$ and $t^2=t+s$.

**Theorem.** Let $l$ be odd and let $P\in E_a(\mathbb{F}_{2^l})$ have odd prime order $r$. Then $\psi(P)\in E_a(\mathbb{F}_{2^{4l}})\setminus E_a(\mathbb{F}_{2^{2l}})$, so $\psi(P)\notin\langle P\rangle$, and $\psi$ is a [distortion map](distortion-maps.md) for $E_a$ over $\mathbb{F}_{2^l}$, $r$, the [Weil pairing](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-of-elliptic-curves/weil-pairing-on-an-elliptic-curve.md) $e_r$ and $P$.

## Depends on

- [Distortion map](distortion-maps.md)
- [Weil pairing on an elliptic curve](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-of-elliptic-curves/weil-pairing-on-an-elliptic-curve.md)

## Proof depends on

- [Weil pairing on an elliptic curve](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-of-elliptic-curves/weil-pairing-on-an-elliptic-curve.md)
- [The subfields of $\mathbb{F}_{p^n}$ correspond to the divisors of $n$](../../../../../FieldTheory/finite-fields/structure-of-finite-fields/subfields-correspond-to-divisors.md)

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Example 26.6.1 (the curves $E_a$), Example 26.6.5 (the automorphism $\psi$), and Section 26.5.2 (two points of order $r$ with $Q\notin\langle P\rangle$ generate $E[r]$, and then $e_r(P, Q)\ne1$ by non-degeneracy of the Weil pairing).
- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23 notes, MIT, Fall 2023, <https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf>, Corollary 23.31 (the Weil pairing of two points of order $r$ is nontrivial exactly when they generate a non-cyclic group).
