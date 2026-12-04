# An equivariant boundary isomorphism extends to an invariant neighborhood

In the KR toric setting, assume k satisfies(dagger), I is a D(P)-invariant ideal of A, F is finitely generated free over k with its D(P)-action, and E is a finitely generated equivariant A-module whose underlying A-module is free. Given an equivariant isomorphism $E/IE\simeq(A/I)\otimes_kF$, there is $h\in A^{D(P)}$, $h\equiv1\pmod I$, for which that isomorphism extends to $E_h\simeq A_h\otimes_kF$.

## Proof sketch

If $I=A$, take $h=0$ and use the zero localization, where the required isomorphism is unique. Otherwise $A/I$ is nonzero, so the quotient isomorphism gives equal finite free ranks. Under the assumed condition(dagger), each character weight space of the finite free k-module F is a projective direct summand and hence free; use the character-grading decomposition to choose weight bases. Lift the quotient map and its inverse to equivariant A-linear maps T and T_prime by equivariant projectivity. The invariant element $h=\det(TT_{\mathrm{prime}})$ is congruent to 1 modulo I. After localization, the product of the two determinants is a unit, so each determinant is a unit and $T_h$ is an isomorphism. Choose its ACTUAL inverse $T_h^{-1}$, which reduces to the inverse quotient map. The raw lift $T_{\mathrm{prime},h}$ need not be that inverse.

## Depends on

## Proof depends on

- [Diagonalizable equivariant projectivity equals underlying projectivity](equivariant-projectivity-underlying-diagonalizable.md)

## Expansion

- Supply the weight-line decomposition, determinant weight calculation, and actual lifting/localization construction. The specified underlying freeness of E is essential; do not assume an equivariant free basis beforehand.

## Sources

- A.Krishna and C.Ravi, Equivariant vector bundles, their derived category and K-theory on affine schemes, Ann.K-Theory 2 (2017), 235–275, DOI 10.2140/akt.2017.2.235 — [source edition](https://msp.org/akt/2017/2-2/akt-v2-n2-p04-p.pdf), Lemma 7.5, p262; character weight splitting in Lemma 5.7 p255.
