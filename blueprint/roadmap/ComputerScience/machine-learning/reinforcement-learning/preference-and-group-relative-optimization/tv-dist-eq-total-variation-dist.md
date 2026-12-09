# Total variation distance of probability vectors as a supremum over events

Let $A$ be a
finite set with a σ-algebra in which every singleton is measurable, and let $p$ and $q$ be
probability vectors on $A$. Then

$$D_{\mathrm{TV}}(p \,\|\, q) = \frac12 \sum_{a \in A} |p(a) - q(a)| = \sup_{B \subseteq A}
|p(B) - q(B)|,$$

where $D_{\mathrm{TV}}$ is `MathlibExt.Probability.MarkovMixing.tvDist`,
$p(B) = \sum_{a \in B} p(a)$, and the supremum is the total variation distance
`totalVariationDist` of the laws of $p$ and $q$ (`stdSimplexMeasure`), a supremum over the
measurable sets $B$, which are all the subsets of $A$.

## Sources

- J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy Optimization*, arXiv:1502.05477v5, Section 3, defines $D_{\mathrm{TV}}(p \,\|\, q) = \frac12 \sum_i |p_i - q_i|$ for discrete probability distributions; it does not state the supremum form.
