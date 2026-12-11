
# Next-generation skill ratio is unique

In the [two-occupation economy with random education costs](two-occupation-economy-with-random-education-costs.md), assume (A1). Then, for every skill ratio $\lambda_t \in [0, 1]$, a competitive equilibrium skill ratio $\lambda_{t+1}$ exists, is unique, and satisfies $\lambda_{t+1} < \bar\lambda$.

## Depends on

- [Two-occupation economy with random education costs](two-occupation-economy-with-random-education-costs.md)

## Proof depends on

- [Kakutani fixed-point theorem](../../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md): a proof prerequisite, for existence.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- the correspondence

    $$\phi(\lambda^e) = \{\sigma(\lambda_t, \lambda^e) + \alpha\, i^n(\lambda_t, \lambda^e) + \beta\, i^s(\lambda_t, \lambda^e) : \alpha, \beta \in [0, 1]\}$$

    on $[0, 1]$ has nonempty compact convex values and a closed graph, because the thresholds are continuous and a mass of indifferent households may educate in any proportion (proof obligation);

- a fixed point of $\phi$ is a competitive equilibrium skill ratio, and it exists by Kakutani's theorem (proof obligation);
- $\phi$ is decreasing on $[0, \bar\lambda]$, since a higher anticipated skill ratio lowers the benefit of education while the sacrifice depends only on $\lambda_t$, which gives uniqueness; and an equilibrium at or above $\bar\lambda$ would give no benefit to education, so at most the fraction $F(0) < \bar\lambda$ of zero-cost children would be educated, a contradiction (proof obligation).

## Sources
- D. Mookherjee and S. Napel, "Intergenerational mobility and macroeconomic history dependence", *Journal of Economic Theory* 137(1):49–78, 2007, <https://doi.org/10.1016/j.jet.2006.03.015> (version read: the publisher's typeset accepted article, marked "article in press"): Section 2, Lemma 1, its proof in the Appendix and footnote 10.
