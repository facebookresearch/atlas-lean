# Noisy-OR formula for disablement and sufficiency

This page asks how the expected disablement and the expected sufficiency of a disease can be computed in three-layer noisy-OR diagnostic networks, the disease models used for counterfactual diagnosis, in terms of probabilities of the factual network.

**Setting.** A three-layer diagnostic Bayesian network has binary risk factors $R$, diseases $D_j$ and symptoms $S$, read as a structural causal model. Each symptom is a **noisy-OR** of its parents: an active parent $D$ switches $S$ on unless its activation fails, independently with probability $\lambda_{D,S}$ (a leak term covers causes outside the model). Given evidence $\mathcal{E}$ with present symptoms $S_{+}$ and absent symptoms $S_{-}$, counterfactual probabilities $P(S' \mid \mathcal{E}, \mathrm{do}(X = x))$ describe the symptoms that would have been observed under an intervention, and are computed with a twin network. Here $S'$ ranges over all counterfactual symptom states, $S'_{+}$ is the set of symptoms present in $S'$, $\mathrm{do}(X = x)$ is the intervention that sets the variable $X$ to the value $x$, and $|\cdot|$ is the number of elements of a set.

**Definitions.** The **expected disablement** of disease $D$ is the expected number of present symptoms that would switch off if $D$ were cured,

$$E_{\mathrm{dis}}(D, \mathcal{E}) = \sum_{S'} |S_{+} \setminus S'_{+}|\, P\bigl(S' \mid \mathcal{E}, \mathrm{do}(D = 0)\bigr),$$

and its **expected sufficiency** is the expected number of present symptoms that would persist if all other direct causes of the present symptoms were switched off,

$$E_{\mathrm{suff}}(D, \mathcal{E}) = \sum_{S'} |S'_{+}|\, P\bigl(S' \mid \mathcal{E}, \mathrm{do}(\mathrm{Pa}(S_{+}) \setminus D = 0)\bigr),$$

where $\mathrm{Pa}(S_{+}) \setminus D$ is the set of all direct causes of the present symptoms other than $D$.

**Notation.** In the formula below, $D_k$ is the disease being scored, $R$ also denotes the risk-factor evidence, and $S_{\pm}$ denotes the symptom evidence, made of the present symptoms $S_{+}$ and the absent symptoms $S_{-}$. $P(S_{\pm} \mid R)$ is the probability of the symptom evidence given the risk-factor evidence. The set $Z$ ranges over all subsets of $S_{+}$, the empty set included, and $P(S_{-} = 0, Z = 0, D_k = 1 \mid R)$ is the probability, given the risk-factor evidence, that every symptom in $S_{-}$ and in $Z$ is absent and disease $D_k$ is present. $\lambda_{D_k, S}$ is the noise parameter of the link from $D_k$ to $S$, the probability that the activation of $S$ by $D_k$ fails.

**Theorem.** In three-layer noisy-OR networks both measures of disease $D_k$ equal
$$\sum_{Z \subseteq S_{+}} (-1)^{|Z|}\, \frac{P(S_{-} = 0, Z = 0, D_k = 1 \mid R)}{P(S_{\pm} \mid R)}\, \tau(k, Z),$$
with $\tau(k, Z) = \sum_{S \in S_{+} \setminus Z} (1 - \lambda_{D_k, S})$ for the expected sufficiency and $\tau(k, Z) = \sum_{S \in Z} \bigl(1 - \frac{1}{\lambda_{D_k, S}}\bigr)$ for the expected disablement.

## Depends on

- [Counterfactual probability given evidence](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/structural-causal-models-and-counterfactuals/cf-prob.md)
- [Expected disablement and sufficiency desiderata](expected-disablement-and-sufficiency-desiderata.md)

## Proof depends on

- [Counterfactual probability given evidence](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/structural-causal-models-and-counterfactuals/cf-prob.md)
- [Expected disablement and sufficiency desiderata](expected-disablement-and-sufficiency-desiderata.md)

## Expansion

In a noisy-OR model the exogenous noise of each parent-symptom link is a Bernoulli failure, so conditioning the twin network on the factual evidence and intervening on the disease reduces to inclusion-exclusion over which present symptoms are turned off, giving the alternating sum; each term needs only ordinary posterior queries of the factual network.

## Sources

- J. G. Richens, C. M. Lee, S. Johri, "Improving the accuracy of medical diagnosis with causal machine learning", Nature Communications 11 (2020), Theorem 2 and Eqs. 5-7 (Results, section "Noisy-OR twin diagnostic networks"), <https://doi.org/10.1038/s41467-020-17419-7> (PMC7419549).
