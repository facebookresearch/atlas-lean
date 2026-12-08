# Maximum credible population allele frequency for a Mendelian variant

**Maximum credible population allele frequency for a Mendelian variant** (Whiffin et al.
2017). Let a parental genotype law `P` on ordered pairs of alleles of a finite type give the
population's genotypes the Hardy–Weinberg law `offspring P`, with allele frequencies
`p = gamete P`, and write `H(g)` for `(offspring P g).toReal`. Let an individual of genotype `g`
be affected with weight `f g` (a probability when `0 ≤ f g ≤ 1`), for any real function `f`: the
prevalence is `prevalence = ∑_g H(g) · f(g)`, of which the individuals with a genotype in a set
`C` make up `∑_{g ∈ C} H(g) · f(g)`.

1. **Dominant model.** Let `v` be an allele of frequency `q = p(v)`, with carriers
   `C_v = {(a, b) | a = v ∨ b = v}`. Assume `A ≥ 0`, `φ > 0` and `prevalence ≤ π`; that the
   carriers, whose cases are attributed to `v`, make up at most a fraction `A` of the prevalence,
   `∑_{g ∈ C_v} H(g) · f(g) ≤ A · prevalence`; and that their mean penetrance is at least `φ`,
   `φ · ∑_{g ∈ C_v} H(g) ≤ ∑_{g ∈ C_v} H(g) · f(g)`. Then the carrier frequency
   `carrierProb q = 1 - (1 - q)²` is at most `2 · q_max`, where `q_max = π · A / (2 · φ)`
   (`maxCredibleAFDominant`), and `q ≤ q_max + 2 · q_max²`. To first order in `q` the carrier
   frequency is `2 · q`, and the bound reads `q ≤ q_max`.
2. **Recessive model.** Let `S` be a finite set of alleles, a gene's pathogenic alleles, of total
   frequency `q_S = ∑_{a ∈ S} p(a)`, and `v` an allele with `p(v) ≤ A · q_S`. Assume `G ≥ 0`,
   `A ≥ 0`, `φ > 0` and `prevalence ≤ π`; that the genotypes with both alleles in `S`, whose
   cases are attributed to the gene, make up at most a fraction `G` of the prevalence,
   `∑_{g ∈ S × S} H(g) · f(g) ≤ G · prevalence`; and that their mean penetrance is at least `φ`,
   `φ · ∑_{g ∈ S × S} H(g) ≤ ∑_{g ∈ S × S} H(g) · f(g)`. Then `p(v) ≤ A · √(π · G / φ)`
   (`maxCredibleAFRecessive`).
3. **Maximum tolerated allele count.** For `n` chromosomes and a frequency `q ≥ 0`, the count
   `c = maxToleratedCount n q` is the smallest with `P(Poisson(n · q) ≤ c) ≥ 0.95`:
   `P(Poisson(n · q) ≤ c) ≥ 0.95`, and `P(Poisson(n · q) ≤ c') < 0.95` for every `c' < c`. For
   every frequency `0 ≤ f ≤ q`, `P(Poisson(n · f) > c) ≤ 0.05`, so the test that rejects the
   frequencies at most `q` when the count exceeds `c` has level `5%`. If `n > 0` and `q > 0`,
   then `P(Poisson(n · q) > c) > 0`.
4. **Filtering allele frequency.** Let `n > 0`. For every count `k` and frequency `q > 0`,
   `q ≤ filteringAF n k` if and only if `maxToleratedCount n q < k`: a variant is flagged for a
   disorder of maximum credible frequency `q` exactly when its count exceeds the disorder's
   maximum tolerated count. For `k > 0`, `filteringAF n k` is the largest `f ≥ 0` with
   `maxToleratedCount n f < k`, and `P(Poisson(n · filteringAF n k) ≥ k) = 0.05`, so that
   `n · filteringAF n k` is Garwood's exact lower `95%` limit for a Poisson mean after observing
   `k`. For every frequency `f ≥ 0`, if `K` has law `Poisson(n · f)`, then
   `P(filteringAF n K ≤ f) ≥ 0.95`: `filteringAF n K` is a lower one-sided `95%` confidence bound
   for `f`.
5. **Hypertrophic cardiomyopathy.** `maxCredibleAFDominant (1/500) (1/50) (1/2) = 4 · 10⁻⁵` and
   `maxToleratedCount 121412 (4 · 10⁻⁵) = 9`, at the Poisson mean `121412 · 4 · 10⁻⁵ = 4.85648`;
   for `φ = 1`, `maxCredibleAFDominant (1/500) (1/50) 1 = 2 · 10⁻⁵` and
   `maxToleratedCount 121412 (2 · 10⁻⁵) = 5`, at the mean `2.42824`.
