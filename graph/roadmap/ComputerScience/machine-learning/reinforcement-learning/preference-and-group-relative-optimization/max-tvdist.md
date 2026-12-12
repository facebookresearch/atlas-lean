# Maximal total variation distance between two stochastic policies

For stochastic policies
$\pi$ and $\tilde\pi$ with states in a set $S$ and actions in a finite set $A$, the maximal total
variation distance is

$$D^{\max}_{\mathrm{TV}}(\pi, \tilde\pi) = \sup_{s \in S} D_{\mathrm{TV}}(\pi(\cdot \mid s) \,\|\,
\tilde\pi(\cdot \mid s)),$$

where $D_{\mathrm{TV}}(p \,\|\, q) = \frac12 \sum_{a \in A} |p(a) - q(a)|$
(`MathlibExt.Probability.MarkovMixing.tvDist`), and the supremum over an empty set of states is
$0$.

## Sources

- J. Schulman, S. Levine, P. Moritz, M. I. Jordan and P. Abbeel, *Trust Region Policy Optimization*, arXiv:1502.05477v5, Section 3, which defines $D_{\mathrm{TV}}(p \,\|\, q) = \frac12 \sum_i |p_i - q_i|$ for discrete probability distributions and, for its finite set of states, $D^{\max}_{\mathrm{TV}}(\pi, \tilde\pi) = \max_s D_{\mathrm{TV}}(\pi(\cdot \mid s) \,\|\, \tilde\pi(\cdot \mid s))$, equation (7).
