# Positivity of real Hilbert-module Gram matrices

For a real Hilbert B-module E and x_1,...,x_n∈E, the matrix G=[⟨x_i,x_j⟩] is positive in M_n(B). The pairing satisfies ||⟨x,y⟩||≤||x||||y||.

## Proof sketch

For every real B-column b, b*Gb=⟨sum x_i b_i,sum x_i b_i⟩≥0. Let G_minus be the negative part from real matrix functional calculus. Taking b=G_minus e_j gives−(G_minus³)_(jj)≥0, while these diagonal entries are positive. They are therefore zero. In a faithful real Hilbert representation a positive block matrix with zero diagonal has zero off-diagonal entries, by scalar Cauchy–Schwarz; hence G_minus=0. For the pairing bound apply the same positivity to its2-by-2 Gram matrix: its diagonal norm bounds give ||⟨x,y⟩||²≤||⟨x,x⟩||||⟨y,y⟩||.

## Depends on

- [Real Hilbert C*-modules](../../real-hilbert-cstar-module.md)

## Proof depends on

- [Continuous functional calculus in a real C*-algebra](real-continuous-functional-calculus.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, MSRI Publications 5, Cambridge University Press, 1998; slightly corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/book6.pdf), §13.1 inner-product axioms and Cauchy–Schwarz argument, with §19.9.7 real-case convention.
- Jeffrey L. Boersema, Terry A. Loring and Efren Ruiz, Pictures of KK-theory for real C*-algebras and almost commuting matrices, Banach Journal of Mathematical Analysis 10 (2016), 27–47, DOI 10.1215/17358787-3163312; arXiv:1210.3133v2 — [source edition](https://arxiv.org/pdf/1210.3133v2), Definition2.1(i), general real Hilbert-module setting.
