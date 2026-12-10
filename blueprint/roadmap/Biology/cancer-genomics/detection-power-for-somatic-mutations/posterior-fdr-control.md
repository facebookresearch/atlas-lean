# Posterior FDR control for somatic calls

Index `m` candidate calls by `Fin m`, and let `μ`
be the posterior law of the set `H0 ω` of calls that are not somatic tumour variants, with each
event `{i ∈ H0}` measurable. With `p i = μ {i ∉ H0}` the posterior probability that call `i` is a
somatic tumour variant:

1. for every call set `C`, the posterior expectation of the false discovery proportion
   `|C ∩ H0| / max |C| 1` is `FDR(C) = (1 / |C|) ∑_{i ∈ C} (1 - p i)` (`0` for `C = ∅`);
2. if the calls are sorted by `1 - p i` in ascending order (`p` antitone) and `γ ≥ 0`, the longest
   prefix whose running mean of `1 - p i` stays at most `γ` (`bayesFDRCount p γ` calls) has
   `FDR ≤ γ`, every set with `FDR ≤ γ` is no larger, every shorter prefix also has `FDR ≤ γ`, and
   every longer prefix (up to `m`) has `FDR > γ`.

## Sources

- Köster et al., Genome Biology 21 (2020), 98, "False discovery rate control".
