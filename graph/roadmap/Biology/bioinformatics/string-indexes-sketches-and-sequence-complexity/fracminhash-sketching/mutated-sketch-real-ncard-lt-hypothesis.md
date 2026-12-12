# False-negative control of the single-reference test

Let `G` be a finite sketch of a
countable type of `k`-mers, let `k` be the `k`-mer length, let `A ≥ 0` be the ANI threshold and
`α ≤ 1` the level, and let the true ANI `a ∈ [0, 1]` satisfy `A ≤ a`. Then the randomly mutated
sketch `G^a` contains fewer than `q(|G|, k, A, α)` `k`-mers with probability at most `1 - α`:

$$P\bigl(|G^a| < q(|G|, k, A, \alpha)\bigr) \le 1 - \alpha.$$

## Sources

- D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.3, Definition 3 and Algorithm 1, https://doi.org/10.1093/bioinformatics/btae047.
