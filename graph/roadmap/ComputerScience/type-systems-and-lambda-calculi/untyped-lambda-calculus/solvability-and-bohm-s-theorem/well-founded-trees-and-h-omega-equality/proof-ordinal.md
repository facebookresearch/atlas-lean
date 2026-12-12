# Ordinal of an Hω proof

Consider a well-founded proof tree $\mathcal D$ presented with normal endpieces. Its ordinal $o(\mathcal D)$
is defined recursively. Write $\oplus$ for Hessenberg’s natural sum of ordinals: align the exponents
in their Cantor normal forms and add the coefficients at each exponent.

- For a degenerate endpiece ($t=0$), $o(\mathcal D)=1$.
- For a final ω-rule, enumerate its premise proofs as $\mathcal D_1,\mathcal D_2,\ldots$. Then $o(\mathcal D)=\omega^\theta$,
  where $\theta$ is the supremum over $i\ge1$ of the finite sums $o(\mathcal D_1)\oplus\cdots\oplus o(\mathcal D_i)$.
- For a normal endpiece with $t>0$, let $\mathcal D_1,\ldots,\mathcal D_t$ prove its direct ω-rule
  conclusions. Then $o(\mathcal D)=1\oplus o(\mathcal D_1)\oplus\cdots\oplus o(\mathcal D_t)$.

## Depends on

- [Normal endpieces of Hω proofs](normal-endpieces.md)

## Proof depends on

None.

## Sources

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), §6, especially Definition 6.1, p. 8.
