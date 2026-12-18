# Integrating over genealogies versus plug-in inference

Inference that fixes one estimated genealogy and treats it as observed discards the uncertainty in the genealogy that integrated inference carries. For a square-integrable statistic $h$ of the data $D$ and the genealogy $g$, the law of total variance gives $\mathrm{Var}(h) = E[\mathrm{Var}(h \mid g)] + \mathrm{Var}(E[h \mid g])$, while a variance computed at a fixed estimate $\hat g$ is $\mathrm{Var}(h \mid g = \hat g)$, which in general differs from both terms and in particular omits the between-genealogy term. By Jensen's inequality, if $f$ is convex and $E[\hat g \mid g] = g$, then $E[f(\hat g) \mid g] \ge f(g)$, with strict inequality when $f$ is strictly convex and $\hat g$ is not almost surely constant given $g$; a plug-in estimate $f(\hat g)$ is then biased upward for $f(g)$. Stern, Wilton and Nielsen (2019, Results and Discussion) illustrate both effects for the selection coefficient $s$: importance-sampling estimates that integrate over sampled genealogies have larger variance than estimates from the true local tree, reflecting uncertainty in the tree (their Figure 5 against Supplementary Figure S1); point estimates of $s$, of its timing and of the frequency trajectory were strongly affected by biases of the genealogy sampler, which produced more recent coalescences than the true trees (Supplementary Figure S5); and scalable genealogy-inference methods return a point estimate of the local tree without its uncertainty.

## Depends on


- [Jensen's inequality](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Tower property of conditional expectation](../../../../../Probability/foundations/conditional-expectation/tower-property/tower-property.md)
- [Total variance splits into true-score and error variance](../../../../../Probability/statistical-estimation/item-response-models/reliability-and-generalizability/variance-eq-variance-cond-exp-add-varian.md)
- [Selection coefficient estimate from sampled local trees](selection-from-sampled-trees.md)

## Expansion

1. Specialize total expectation and total variance to a square-integrable statistic of the data and genealogy, distinguishing the average conditional variance from the variance at a fixed estimated tree.
2. Derive the conditional bias of a nonlinear plug-in estimate $f(\hat g)$, stating the domain and integrability conditions for conditional Jensen and the conditions for strict inequality. Nonlinearity alone does not determine the sign of the bias.
3. Give a worked comparison of a plug-in estimate of $\theta$ based on the total length of an estimated tree with an estimate that integrates over genealogies under the same mutation model.
4. Document the increase in sampling variability of the selection coefficient estimates relative to the true-tree benchmark (Fig. 5 versus Supplementary Fig. S1). Use the fold-excess diagnostic to describe the observed excess of recent coalescences, and distinguish that observation from the reported sensitivity of estimates of selection strength, onset time, and the allele-frequency trajectory to sampler bias (Results, Inferring extremely recent selection; Supplementary Fig. S5). These are simulation findings, not general variance or bias inequalities.

## Proof depends on

- [Fold excess of coalescences in sampled trees](coalescence-fold-excess.md)

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, An approximate full-likelihood method for inferring selection and allele frequency trajectories from DNA sequence data, PLoS Genet. 15 (2019), e1008384, Results (Figure 5, Supplementary Figures S1 and S5) and Discussion. <https://doi.org/10.1371/journal.pgen.1008384>
