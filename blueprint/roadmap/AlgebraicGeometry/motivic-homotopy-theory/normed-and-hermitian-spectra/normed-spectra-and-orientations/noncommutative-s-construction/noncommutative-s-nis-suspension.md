# Excision turns the S sequence into suspension

For R commutative, in the excisive presheaf localization P_exc(SmNC_R) the canonical S map gives |Seq|≃Σ r_(Mod_R). More generally, for D∈Cat_R^fp, the sequence with nth term r_(K_n⊗_R D) has realization equivalent to Σ r_D. These are natural suspension equivalences from the noncommutative excision square.

## Proof sketch

Transpose the kernel square to K_n→0 over C_n→Mod_R. Its lower horizontal map U_n is monogenic, so it is a noncommutative excision square. Opposite Yoneda and excisive localization give the cofiber sequence r_(Mod_R)→r_(C_n)→r_(K_n) in each degree. The sequence is coherent in n and realization preserves its pushout. The middle realization contracts by the path comparison, so the last is suspension. Tensoring with compactly generated D preserves the exact pullback/localization square by dualizability; the same argument gives the D-valued result.

## Depends on

- [Evaluation at the initial ordinal gives an exact localization](ordinal-evaluation-localization.md)
- [Ordinal representables give the S sequence and its path object](ordinal-sequence-path-comparison.md)
- [Noncommutative excision squares](../noncommutative-excision-square.md)
- [Excisive noncommutative presheaves](excisive-noncommutative-presheaves.md)
- [Geometric realization of a simplicial object](../../../../../CategoryTheory/higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/simplicial-geometric-realization.md)

## Proof depends on

- [Compactly generated linear categories are dualizable](../../../../../CategoryTheory/monoidal-categories/higher-algebra/derived-morita-theory/stable-linear-categories/compact-generated-linear-categories-dualizable.md)

## Sources

- Tom Bachmann and Marc Hoyois, Norms in motivic homotopy theory, Astérisque 425 (2021), DOI 10.24033/ast.1147 — [source edition](https://doi.org/10.24033/ast.1147), §15.1–15.2, pp83–86, exact/monogenic excision and its presheaf localization.
- Marco Robalo, K-theory and the bridge from motives to noncommutative motives, Advances in Mathematics 269 (2015), 399–550, DOI 10.1016/j.aim.2014.10.011 — [source edition](https://doi.org/10.1016/j.aim.2014.10.011), Construction4.14 and Remark4.44 identify the S representables used in the square.
- Friedhelm Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), 318–419 — [source edition](https://doi.org/10.1007/BFb0074449), Lemma1.5.1, p341, path contraction giving the suspension map.
