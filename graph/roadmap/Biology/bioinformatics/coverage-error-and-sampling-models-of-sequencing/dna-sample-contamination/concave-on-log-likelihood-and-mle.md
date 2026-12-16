# Concave log-likelihood for variant proportions in pooled viral sequencing

Let `P` be an `s × v` signature matrix with entries in `[0, 1]`, `ca i` and `cr i` the alternate
and reference read counts at site `i`, `S = simplex v` the simplex of proportions `w`
(`w j ≥ 0`, `∑ j, w j = 1`), `L = likelihood P ca cr`, `ℓ = logLikelihood P ca cr` and
`D = effectiveDomain P ca cr` the set of `w ∈ S` with `(P *ᵥ w) i > 0` at every site with
`ca i > 0` and `(P *ᵥ w) i < 1` at every site with `cr i > 0`, where
`(P *ᵥ w) i = ∑ j, P i j * w j`. Then:

1. *Model.* For `w ∈ S`, every `(P *ᵥ w) i` lies in `[0, 1]` and
   `L(w) = ∏ i, P(Bin(ca i + cr i, (P *ᵥ w) i) = ca i)`, the probability of the counts when the
   `ca i + cr i` reads at each site independently carry the alternate allele with probability
   `(P *ᵥ w) i`, with Mathlib's binomial law `ProbabilityTheory.binomial`.
2. *Likelihood (Lemma 1).* `L(w) = 0` for `w ∈ S` outside `D`. For `w ∈ D`, `L(w) > 0` and
   `log L(w) = ℓ(w) + ∑ i, log (choose (ca i + cr i) (ca i))`: up to a constant that does not
   depend on `w`, the log-likelihood is `ℓ`.
3. *Concavity (Lemma 2).* `ℓ` is concave on `D` (`ConcaveOn`, which includes the convexity of
   `D`). On all of `S` the likelihood is log-concave: `L(x) ^ a * L(y) ^ b ≤ L(a • x + b • y)`
   for `x, y ∈ S` and `a, b ≥ 0` with `a + b = 1`. If every entry of `P` lies in `(0, 1)`, then
   `D = S`.
4. *Local maximizers.* Every local maximizer of `L` on `S` is a global maximizer of `L` on `S`,
   and every local maximizer of `ℓ` on `D` is a global maximizer of `ℓ` on `D`.
5. *Maximum likelihood as a convex program.* If `v > 0`, `L` attains its maximum on `S`. If `D`
   is nonempty, the maximizers of `L` on `S` are exactly the maximizers of `ℓ` on `D`.
6. *Uniqueness.* If `D` is nonempty and `ℓ` is strictly concave on `D`, `L` has exactly one
   maximizer on `S`. `ℓ` is strictly concave on `D` when the rows of `P` at the sites with reads
   have full column rank: `(P *ᵥ u) i = 0` at every site with `ca i + cr i > 0` only for `u = 0`.

The model, the likelihood `L` and Lemmas 1 and 2 are those of R. Valieris, R. Drummond,
A. Defelicibus, E. Dias-Neto, R. A. Rosales and I. T. Silva, *A mixture model for determining
SARS-Cov-2 variant composition in pooled samples*, arXiv:2110.01117 (2021), Section 2 and
Section 3.4, with proofs in its Appendix; the source states the concavity on all of `S`, where
`ℓ` is `-∞` at the points of `S` outside `D`. The source does not state items 4 to 6; it maximizes
`ℓ` over `S` as a convex program.
