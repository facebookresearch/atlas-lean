# Eligibility and minimality of the gene score

**Eligibility and minimality of the gene score** (Doench et al. 2016, Methods, "STARS"). Let
`P` be the set of the perturbations of a gene that pass the threshold keeping the top `θ * N` of
the `N` perturbations of the experiment, let `k i` be the within-gene rank of a passing
perturbation among them, and let `b i` be its binomial mass. Then:

1. the gene has no score exactly when at most one of its perturbations passes the threshold;
2. a real number `s` is the gene's score exactly when at least two of its perturbations pass the
   threshold and `s` is the least of the masses `b i` of the passing perturbations;
3. every passing perturbation has within-gene rank at least `1`, and, when the overall ranks are
   distinct, the first passing perturbation, the one of least overall rank among them, has
   within-gene rank `1`, so the eligibility rule does not remove `k = 1` from the minimum.
