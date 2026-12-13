# Im-Fernando-Gianola ignorability of selection for likelihood inference

In a Gaussian animal model where selection decides which animals are recorded using only earlier records, the selection mechanism is ignorable: the profile likelihood is proportional to the Gaussian mixed-model likelihood of the recorded animals, using relationships among all animals in the pedigree.

Let a pedigree of $n$ animals have additive values $u\sim N(0,A\sigma_u^2)$, $A$ the positive definite numerator relationship matrix of the whole pedigree, and potential records $y=X\beta+u+e$ with $e\sim N(0,I\sigma_e^2)$ independent of $u$, $\sigma_u^2,\sigma_e^2>0$; let a selection record $s$ (which animals are recorded and used as parents) arise sequentially by generation, with $\Pr(s\mid y,\psi)$ depending on $y$ only through the recorded part $y_{\mathrm{obs}}(s)$, let $(\beta,\sigma_u^2,\sigma_e^2)$ and $\psi$ vary independently, and assume the realized selection record has $\Pr(s\mid y_{\mathrm{obs}},\psi)>0$ for some $\psi$.

**Theorem (Im, Fernando and Gianola, 1989).** Under the hypotheses above, with $X_o$, $A_{oo}$ the rows (and columns) of recorded animals,

$$
L(\beta,\sigma_u^2,\sigma_e^2,\psi\mid y_{\mathrm{obs}},s)=\Pr(s\mid y_{\mathrm{obs}},\psi)\cdot\phi\bigl(y_{\mathrm{obs}};\,X_o\beta,\ A_{oo}\sigma_u^2+I\sigma_e^2\bigr),
$$

where $\phi(\cdot;\mu,V)$ is the Gaussian density. Hence the profile likelihood $\sup_\psi L$ is a positive multiple of the recorded-data likelihood $\phi(y_{\mathrm{obs}};X_o\beta,A_{oo}\sigma_u^2+I\sigma_e^2)$, so their maximizers in $(\beta,\sigma_u^2,\sigma_e^2)$ agree whenever they exist; a joint maximizer in $(\beta,\sigma_u^2,\sigma_e^2,\psi)$ exists only if the selection factor also attains its supremum. For Bayesian inference with independent priors on $(\beta,\sigma_u^2,\sigma_e^2)$ and $\psi$, if the recorded-data posterior normalizer and $\int\Pr(s\mid y_{\mathrm{obs}},\psi)\,\pi(d\psi)$ are both positive and finite, the marginal posterior of $(\beta,\sigma_u^2,\sigma_e^2)$ equals the recorded-data posterior. This is Rubin's missing-at-random factorization applied to the animal model.

## Depends on

- [Likelihood factorization under missing at random](../../../../Probability/causal-inference/ignorability-of-the-missingness-mechanism-for-li/likelihood-factorization.md)

## Proof depends on

- [Likelihood factorization under missing at random](../../../../Probability/causal-inference/ignorability-of-the-missingness-mechanism-for-li/likelihood-factorization.md)
- [Profile observed likelihood proportional under realized MAR](../../../../Probability/causal-inference/ignorability-of-the-missingness-mechanism-for-li/i-sup-likelihood-proportional-of-realize.md)
- [Marginal law of the mixed-model response](../../../quantitative-genetics/linear-mixed-models-and-blup/map-mixed-model-response.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The animal model with sequential selection of recorded animals.
2. Missing-at-random factorization of the observed-data likelihood and the Gaussian marginal of recorded animals.
3. Equivalence of likelihood and Bayesian inferences with and without modelling selection.

## Sources

- [S. Im, R. L. Fernando and D. Gianola, *Likelihood inferences in animal breeding under selection: a missing-data theory view point*, Genetique Selection Evolution 21 (1989), 399-414](https://doi.org/10.1186/1297-9686-21-4-399)
