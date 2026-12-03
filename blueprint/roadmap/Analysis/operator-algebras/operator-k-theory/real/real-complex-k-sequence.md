# Exact sequence comparing real and complex operator K-theory

For a separable real C*-algebra A, there is a natural long exact sequence ...→KO_(q−1)(A)→^(eta)KO_q(A)→^c K_q(A_C)→^delta KO_(q−2)(A)→..., q∈Z. The eta arrow is multiplication by the nonzero generator of KO1(R)=Z/2. Normalize the single reflected-boundary sign by delta_2(beta)=2 in the scalar coefficient case; then delta_q is inverse complex Bott multiplication followed by realification r_(q−2).

## Proof sketch

Use the actual CP-section reflected interval extension, with centre evaluation a real star homotopy equivalence to A. The reflected ideal is S_inverse A, and the proved real suspension cancellation shifts its KKO degree by−1, turning the extension boundary q→q−1 into the displayed q→q−2. The complex-coefficient cycle correspondence identifies the endpoint algebra with the ordinary complex K group and the constant/endpoint composite with complexification. The shared real semisplit long exact sequence supplies exactness. Its small scalar coefficient class chi is eta because K1(C)=0 makes Z→Z/2 onto. The other small class lies in KKO_(−2)(C,R)≅Z; its image on K2(C) is2Z, so it is±beta_inverse r. The stated boundary orientation chooses the positive sign. Every subsequent coefficient map is exterior multiplication by that same normalized class.

## Depends on

- [Complexification in real operator K-theory](complexification-map.md)
- [Realification in operator K-theory](realification-map.md)
- [Eight-periodicity of real operator K-theory](real-bott-eight-periodicity.md)

## Proof depends on

- [The reflected extension gives small real boundary classes](proof-foundations/real-complex-comparison/reflected-extension-small-boundary-classes.md)
- [The reflected extension map is multiplication by eta](proof-foundations/real-complex-comparison/real-complex-eta-identification.md)
- [Normalize the reflected boundary as inverse Bott then realification](proof-foundations/real-complex-comparison/real-complex-boundary-identification.md)
- [Ordinary and reflected real suspension cancel in KKO](proof-foundations/suspension-degrees/real-suspension-inverse-equivalence.md)
- [The integer-graded real KK semisplit long exact sequence](../noncommutative-geometry-and-k-theory/kk-theory/real/mapping-cones-and-exactness/real-semisplit-kk-long-exact-sequence.md)

## Sources

- Thomas Schick, Real versus complex K-theory using Kasparov’s bivariant KK-theory, Algebraic & Geometric Topology 4 (2004), 333–346 — [source edition](https://arxiv.org/pdf/math/0311295), Theorem2.1, published p.335; full proof of Theorem2.16 via(3.12)–(3.14) and Remark3.15, published pp.342–344.
- Jeffrey L. Boersema, Real C*-algebras, united KK-theory, and the universal coefficient theorem, K-Theory 33 (2004), 107–149, DOI 10.1007/s10977-004-1961-1; arXiv:math/0302335v2 author version — [source edition](https://arxiv.org/pdf/math/0302335v2), Theorem2.3 real semisplit long exactness, author p.6.

- Thomas Schick, Real versus complex K-theory using Kasparov’s bivariant KK-theory, Algebraic & Geometric Topology 4 (2004), 333–346 — [checked edition](https://arxiv.org/pdf/math/0311295), Theorem 2.1 and proof via Theorem 2.16, published pp. 335 and 342–344.
