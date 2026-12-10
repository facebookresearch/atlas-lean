# Validity of the max-p conjunction test

This page asks how to test whether a single SNP is associated with both of two traits at once. The candidate test uses the larger of the two per-trait p-values as the p-value against the conjunction null. The page considers whether that test holds its level, whatever the dependence between the two p-values.

For one SNP tested for association with two traits, let $p_1, p_2$ be the two p-values, where $p_i$ tests the null $H_{0i}$ that the SNP is not associated with trait $i$ ($i = 1, 2$). Consider the **conjunction null** $H_0 = H_{01} \cup H_{02}$ (at least one trait is not associated), whose rejection asserts that the SNP is associated with both traits. A configuration in $H_0$ is any state of the two associations under which at least one $H_{0i}$ holds. The level of the test is $\alpha \in (0,1)$. The conjunction p-value is

$$P_{\mathrm{conj}} = \max(p_1, p_2),$$

and the test rejects $H_0$ when $P_{\mathrm{conj}} \le \alpha$. A p-value $p_i$ is super-uniform under $H_{0i}$ when $P(p_i \le \alpha) \le \alpha$ whenever $H_{0i}$ holds.

**Theorem.** The conjunction p-value $P_{\mathrm{conj}}$ gives a valid level-$\alpha$ test: if each $p_i$ is super-uniform under its own null ($P(p_i \le \alpha) \le \alpha$ when $H_{0i}$ holds), then $P(P_{\mathrm{conj}} \le \alpha) \le \alpha$ under every configuration in $H_0$, with no assumption on the dependence between $p_1$ and $p_2$.

## Depends on

- [Valid p-value](../../../../../Probability/hypothesis-testing/valid-p-values-and-false-discovery-proportion/is-valid-pvalue.md)

## Proof depends on

None.

## Expansion

Validity: under $H_0$ some $H_{0i}$ holds, and $\{\max(p_1,p_2) \le \alpha\} \subseteq \{p_i \le \alpha\}$, so $P(P_{\mathrm{conj}} \le \alpha) \le P(p_i \le \alpha) \le \alpha$. When both nulls hold and the p-values are independent and uniform, $P(P_{\mathrm{conj}} \le \alpha) = \alpha^2$, which is the source of the conservativeness. Conjunction inference differs from meta-analysis, which rejects when at least one null is false.

## Sources

- B. Franke, J. L. Stein, S. Ripke, V. Anttila, D. P. Hibar, K. J. E. van Hulzen, A. Arias-Vasquez, J. W. Smoller, T. E. Nichols, M. C. Neale et al., "Genetic influences on schizophrenia and subcortical brain volumes: large-scale proof of concept", Nature Neuroscience 19 (2016), Online Methods ("Conjunction analysis"), <https://doi.org/10.1038/nn.4228>, PMCID: PMC4852730.
