# Flat coefficients give the perfect-module tensor formula

Let $R$ be a commutative ring spectrum and $N$ an $R$-module for which $\pi_*N$ is flat over the graded-commutative ring $\pi_*R$. For every perfect $R$-module $P$, the natural graded coefficient map

$$
\pi_*P\otimes_{\pi_*R}\pi_*N\longrightarrow\pi_*(P\otimes_RN)
$$

is an isomorphism. Flatness is in the graded sense: tensoring with $\pi_*N$ is exact on graded right $\pi_*R$-modules.

## Proof sketch

Use the stable module category of the compact-generation theorem. The coefficient map is an isomorphism for $R$ and its shifts and is preserved by finite coproducts and retracts. For a cofiber sequence $P'\to P\to P''$, flatness makes the tensor of the coefficient long exact sequence exact. Comparing it with the long exact sequence of relative tensor spectra gives a map of five-term exact sequences. The five lemma proves the middle comparison from the two outside comparisons. The resulting thick subcategory contains every perfect module.

## Depends on

- [perfect ring module spectrum](perfect-ring-module-spectrum.md)
- [graded module over commutative base](../../../../../../Algebra/modules/graded-module-constructions/graded-module-over-commutative-base.md)
- [graded module balanced tensor](../../../../../../Algebra/modules/graded-module-constructions/graded-module-balanced-tensor.md)
- [relative smash of module spectra](../../../relative-smash-of-module-spectra.md)

## Proof depends on

- [ring module compact generation](ring-module-compact-generation.md)
- [original grp cat five lemma](../../../../../../Algebra/not-yet-classified/exactness-transport/original-grp-cat-five-lemma.md)

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, AGT15(2015)2065–2131, DOI10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Theorem2.9 proof (1)⇒(2), p.2073, displayed five-term exact-sequence argument.
