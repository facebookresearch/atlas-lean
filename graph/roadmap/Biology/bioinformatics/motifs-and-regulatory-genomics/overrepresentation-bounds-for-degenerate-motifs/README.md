# Overrepresentation bounds for degenerate motifs

Bounding the statistical significance of a degenerate (composite) sequence motif by the significance of the exact words it covers, which justifies starting degenerate motif searches from highly overrepresented non-degenerate words.

The source follows these statements with an observation and a search procedure, neither of which it proves. On how tight the bound is, from its simulation of two motifs: "Thus, it appears that Sig($k_1$, $\lambda_1$) + Sig($k_2$, $\lambda_2$) bounds Sig($k_1 + k_2$, $\lambda_1 + \lambda_2$) and that this bound is extremely tight when $k_1 \approx k_2$ and $\lambda_1 \approx \lambda_2$." (Results, "Sig score is bounded", with Figure 1A). On the search: "Theorem 1 implies that the search for the most overrepresented degenerate motifs can start with the most overrepresented non-degenerate motifs, provided the number of instantiations is not too large with respect to the level of overrepresentation." (Methods, "Leveraging a bounded Sig"), and of its hill-climbing algorithm, "This approach sacrifices guaranteed optimality for a reduction in running time from $O(2^l)$ to $O(l^2)$." (Methods, "Leveraging a bounded Sig"). It also writes "Finally, the bound stated in Theorem 1 holds for all (-log)-transformed probability distributions." (Discussion); the form stated here for independent real random variables with positive tail probabilities is [Composite Motif sig le sum](composite-motif-sig-le-sum.md). Source: J. M. Carlson, A. Chakravarty, R. S. Khetani and R. H. Gross, "Bounded search for de novo identification of degenerate cis-regulatory elements", BMC Bioinformatics 7 (2006), 254, <https://doi.org/10.1186/1471-2105-7-254>.

- [Poisson Tail Probability](poisson-tail-probability.md)
- [Sig Score](sig-score-2.md)
- [Composite Motif sig le sum](composite-motif-sig-le-sum.md)
- [Sig score of a composite motif](sig-score-of-a-composite-motif.md)
- [Sig score of a composite motif with independent Poisson counts](sig-score-eq-neg-log-one-sub-poisson-cdf.md)
- [Subadditivity of the Sig score of a composite motif](sig-score-le-sum-sig-score-and-exists-ge.md)
