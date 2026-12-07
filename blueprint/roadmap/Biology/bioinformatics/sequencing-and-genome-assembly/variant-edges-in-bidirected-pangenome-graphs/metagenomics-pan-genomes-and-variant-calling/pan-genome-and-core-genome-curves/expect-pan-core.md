# Expected pan- and core-genome sizes of a random set of genomes

For `k ≤ n`, a uniformly
random `k`-element set `A` of the `n` genomes has

* `𝔼 pan(A) = ∑ f, (1 - C(n - m_f, k) / C(n, k))`: family `f` is missing from the pan-genome of
  `A` exactly when `A` is drawn from the `n - m_f` genomes that lack it;
* `𝔼 core(A) = ∑ f, C(m_f, k) / C(n, k)`: family `f` is in the core genome of `A` exactly when
  `A` is drawn from the `m_f` genomes that contain it.

Here `pan(A)` and `core(A)` count the families present in at least one and in every genome of
`A`, `m_f` is the number of genomes containing a member of family `f`, both sums run over all the
families, `C(a, k)` is the binomial coefficient, `0` for `k > a`, and the expectation is the
average over the `C(n, k)` subsets of size `k`. A family present in no genome adds `0` to both
sums when `k ≥ 1`. For `k = 0`, `A` is empty and both sides are `0` for the pan-genome and the
number of families for the core genome. The pan- and core-genome sizes are those of
N. M. Chaudhari, V. K. Gupta and C. Dutta, *BPGA: an ultra-fast pan-genome analysis pipeline*,
Scientific Reports 6 (2016), 24373, Methods, “Pan-genome profile analysis”.
