# Law of the `L`-wise samples

For a finite set `H` of hyperedges `e : Fin L → V` (the `L`
vertices of `e` in order), a rate `λ ≥ 0`, a per-vertex error rate `p ∈ [0, 1]` and labels `X`,
the product over `e ∈ H` (`Measure.pi`) of the laws `poissonSamples λ (lwiseSample p (X ∘ e))`,
carried to `SampleList (Fin L → Bool)` by `SampleList.mk`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Section 4.2, equations (13)–(14).
