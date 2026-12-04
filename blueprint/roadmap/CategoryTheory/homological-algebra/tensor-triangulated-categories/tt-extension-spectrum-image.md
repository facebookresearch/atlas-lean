# Support images under separable tensor extensions

Let K be a tensor-triangulated category in Balmer’s idempotent-complete convention, A a
commutative separable tt-ring, U_A the forgetful functor and φ_A the spectrum map of
extension of scalars. For a tensor-multiplicative collection S of A-modules,
$φ_A(∩_{s∈S}supp_A(s))=∩_{s∈S}supp_K(U_A s)$. In particular the image of φ_A is supp_K(A).

## Proof sketch

For a point on the right, use the forgetful preimage tensor ideal and the multiplicative
collection formed by S and free modules outside that point. The projection formula makes
them disjoint; tensor-prime existence supplies the desired lift. Taking $S=\{1_A\}$ gives
the whole image.

## Depends on

- [Prime thick tensor ideal](prime-tensor-ideal.md)
- [Balmer support of an object](balmer-support.md)

## Proof depends on

- [The tensor-prime existence lemma](tensor-prime-existence.md)
- [The forgetful preimage of a tensor ideal](tt-forgetful-ideal-preimage.md)

## Sources

- Paul Balmer, Separable extensions in tensor-triangular geometry and generalized Quillen stratification, Annales scientifiques de l’École normale supérieure 49 (2016), 907–925; checked author version arXiv:1309.1808v4 — [checked edition](https://arxiv.org/pdf/1309.1808v4), Theorem 3.4(b, d), Lemmas 3.2–3.3 and proof.
