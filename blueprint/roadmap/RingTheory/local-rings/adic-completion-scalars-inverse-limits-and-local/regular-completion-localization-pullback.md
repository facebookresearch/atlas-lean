# Regular-element completion and localization form a pullback

Let A be a commutative ring and x a non-zero-divisor. With \(\widehat A_{(x)}=\lim_r
A/(x^r)\), the square A→A_hat_(x), A[x^−1]→A_hat_(x)[x^−1] is a pullback. Its underlying
difference map gives the exact sequence \(0\to A\to A[x^{-1}]\oplus\widehat
A_{(x)}\to\widehat A_{(x)}[x^{-1}]\to0\). No Noetherian hypothesis is added to this
regular-element version.

## Proof sketch

Regularity identifies the reductions of the completed ring modulo x^r with A/(x^r), and
also makes x regular on the completion. Thus the two vertical maps are injective and
their cokernels, expressed as the filtered x-power quotient, agree. The resulting
difference map is surjective and its kernel is A, proving the pullback.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)

## Sources

- M. Behrens, The construction of tmf, in Topological Modular Forms, AMS Mathematical Surveys and Monographs 201 (2014), 131–188 — [checked edition](https://academicweb.nd.edu/~mbehren1/papers/buildTMF.pdf), Lemma 8.10 and Remark 8.11, with its cokernel comparison proof.
