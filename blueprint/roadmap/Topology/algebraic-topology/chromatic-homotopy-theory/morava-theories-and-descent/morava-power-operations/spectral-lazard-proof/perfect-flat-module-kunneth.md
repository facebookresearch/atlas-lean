# Flat coefficients give the perfect-module tensor formula

Let $R$ be an associative unital ring spectrum and $N$ a right $R$-module for which $\pi_*N$ is flat as a graded right $\pi_*R$-module: the functor $\pi_*N\otimes_{\pi_*R}-$ on graded left modules is exact. For every perfect left $R$-module $P$, the natural coefficient map

$$
\pi_*N\otimes_{\pi_*R}\pi_*P\longrightarrow\pi_*(N\otimes_RP)
$$

is an isomorphism of graded abelian groups. A left-perfect module is a retract of finite cofiber constructions from shifts of the left regular module. Neither tensor product here is assigned a residual $R$-module structure.

## Proof sketch

Use the stable module category of the compact-generation theorem. The coefficient map is an isomorphism for the left regular module and its shifts and is preserved by finite coproducts and retracts. For a cofiber sequence of left-perfect modules, exactness of $\pi_*N\otimes_{\pi_*R}-$ produces the coefficient long exact sequence. Compare it with the homotopy long exact sequence of the spectrum-valued functor $N\otimes_R-$. Apply the group five lemma degreewise after writing the underlying additive coefficient groups in multiplicative notation; every original map, square and exactness condition is retained. The resulting thick class contains every left-perfect module.

## Depends on

- [perfect ring module spectrum](perfect-ring-module-spectrum.md)
- [graded right module over associative algebra](../../../../../../Algebra/modules/graded-module-constructions/graded-right-module-over-associative-algebra.md)
- [graded right left balanced tensor](../../../../../../Algebra/modules/graded-module-constructions/graded-right-left-balanced-tensor.md)
- [relative smash of module spectra](../../../relative-smash-of-module-spectra.md)
- [graded module over commutative base](../../../../../../Algebra/modules/graded-module-constructions/graded-module-over-commutative-base.md)

## Proof depends on

- [ring module compact generation](ring-module-compact-generation.md)
- [original grp cat five lemma](../../../../../../Algebra/not-yet-classified/exactness-transport/original-grp-cat-five-lemma.md)

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, AGT15(2015)2065–2131, DOI10.2140/agt.2015.15.2065. — [checked source](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Theorem2.9 proof (1) implies (2), p.2073: coefficient tensor and five-term exact-sequence argument, in right/left order.
