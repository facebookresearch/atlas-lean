# A uniform pro-zero criterion for abelian-group-valued functors

Let C admit countable coproducts and let F_r:C→Ab form an inverse tower. If each F_r preserves countable coproducts and lim_r F_r(X)=lim^1_r F_r(X)=0 for every X, then for every r there exists s>r such that F_s→F_r is the zero natural transformation.

## Proof sketch

For each X, countable copies of its tower and the published Mittag–Leffler criterion give eventual zero images. If no uniform stage exists at some fixed r, take a countable coproduct of witnesses indexed by s>r; this contradicts objectwise pro-zero. Keep the fixed-r quantifier in this final argument.

## Depends on

- [is mittag leffler](../../../../../../../CategoryTheory/limits-and-colimits/filtered-diagrams/inverse-systems-and-the-mittag-leffler-condition/is-mittag-leffler.md)
- [subsingleton lim one of is mittag leffle](../../../../../../../CategoryTheory/limits-and-colimits/filtered-diagrams/inverse-systems-and-the-mittag-leffler-condition/subsingleton-lim-one-of-is-mittag-leffle.md)


## Expansion

Prove the countable-copy Mittag–Leffler criterion for the countable direct-sum tower, then use the zero inverse limit to obtain eventual vanishing of each transition into a fixed stage, uniformly in the input.

## Sources

- Dustin Clausen, Akhil Mathew and Matthew Morrow, *K-theory and topological cyclic homology of henselian pairs*, J. Amer. Math. Soc. 34 (2021), 411–473 — [published article](https://doi.org/10.1090/jams/961), Lemma 2.20, p. 424.
- Ioannis Emmanouil, *Mittag-Leffler condition and the vanishing of* $\lim^1$, Topology 35 (1996), 267–271 — [published article](https://doi.org/10.1016/0040-9383(94)00056-5), Corollary 6, as used in the proof of CMM Lemma 2.20.
