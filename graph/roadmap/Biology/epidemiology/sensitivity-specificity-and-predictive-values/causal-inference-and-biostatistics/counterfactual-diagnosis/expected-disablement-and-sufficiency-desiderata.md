# Expected disablement and sufficiency desiderata

This page asks whether two counterfactual measures for ranking the diseases that may explain a patient's symptoms, the expected disablement and the expected sufficiency, meet three minimal desiderata for any such diagnostic measure.

**Setting.** A three-layer diagnostic Bayesian network has binary risk factors $R$, diseases $D_j$ and symptoms $S$, read as a structural causal model. Each symptom is a **noisy-OR** of its parents: an active parent $D$ switches $S$ on unless its activation fails, independently with probability $\lambda_{D,S}$ (a leak term covers causes outside the model). Given evidence $\mathcal{E}$ with present symptoms $S_{+}$ and absent symptoms $S_{-}$, counterfactual probabilities $P(S' \mid \mathcal{E}, \mathrm{do}(X = x))$ describe the symptoms that would have been observed under an intervention, and are computed with a twin network. Here $S'$ ranges over all counterfactual symptom states, $S'_{+}$ is the set of symptoms present in $S'$, $\mathrm{do}(X = x)$ is the intervention that sets the variable $X$ to the value $x$, and $|\cdot|$ is the number of elements of a set. The posterior probability of disease $D$ is $P(D = 1 \mid \mathcal{E})$, the probability that $D$ is present given the evidence $\mathcal{E}$.

**Definitions.** The **expected disablement** of disease $D$ is the expected number of present symptoms that would switch off if $D$ were cured,

$$E_{\mathrm{dis}}(D, \mathcal{E}) = \sum_{S'} |S_{+} \setminus S'_{+}|\, P\bigl(S' \mid \mathcal{E}, \mathrm{do}(D = 0)\bigr),$$

and its **expected sufficiency** is the expected number of present symptoms that would persist if all other direct causes of the present symptoms were switched off,

$$E_{\mathrm{suff}}(D, \mathcal{E}) = \sum_{S'} |S'_{+}|\, P\bigl(S' \mid \mathcal{E}, \mathrm{do}(\mathrm{Pa}(S_{+}) \setminus D = 0)\bigr),$$

where $\mathrm{Pa}(S_{+}) \setminus D$ is the set of all direct causes of the present symptoms other than $D$, and $\mathrm{do}(\mathrm{Pa}(S_{+}) \setminus D = 0)$ is the intervention that switches all of them off.

**Theorem.** Both measures (i) are proportional to the posterior probability of the disease (consistency), (ii) vanish for a disease that cannot cause any present symptom (causality), and (iii) favor diseases that explain more of the present symptoms (simplicity).

## Depends on

- [Counterfactual probability given evidence](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/structural-causal-models-and-counterfactuals/cf-prob.md)

## Proof depends on

- [Counterfactual probability given evidence](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/structural-causal-models-and-counterfactuals/cf-prob.md)

## Remarks

The source's claims beyond the statement above. Expected sufficiency assumes diseases are sufficient causes of their symptoms; the expected disablement is the fallback when that fails (Richens–Lee–Johri, Results, section "Counterfactual diagnosis", the discussion after Definition 2).

## Sources

- J. G. Richens, C. M. Lee, S. Johri, "Improving the accuracy of medical diagnosis with causal machine learning", Nature Communications 11 (2020), Definitions 1-2 and Theorem 1 (Results, section "Counterfactual diagnosis"), the desiderata i–iii (Results, section "Principles for diagnostic reasoning"), <https://doi.org/10.1038/s41467-020-17419-7> (PMC7419549).
