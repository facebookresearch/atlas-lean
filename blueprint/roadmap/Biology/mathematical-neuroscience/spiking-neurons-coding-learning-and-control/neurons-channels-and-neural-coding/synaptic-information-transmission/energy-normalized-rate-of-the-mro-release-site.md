# Energy-normalized rate of the MRO release site

This page concerns a single synaptic release site with short-term depression, modeled as a binary asymmetric channel whose release probabilities depend on its last release outcomes. The question is how much information about the input spikes the site transfers per unit of energy spent on vesicle release.

**Model (binary asymmetric channel with a memory of release outcomes, MRO).** Time is discrete. The input $X = (X_i)$ is an i.i.d. Bernoulli spike train with $P(X_i = 1) = \alpha \in (0,1)$, and $\bar\alpha = 1 - \alpha$. The output $Y_i \in \{0,1\}$ records whether the release site releases a vesicle at time $i$. Given the last $L \ge 1$ release outcomes, the site is in state

$$j = Y_{i-1} + 2Y_{i-2} + \dots + 2^{L-1} Y_{i-L}, \qquad 0 \le j \le 2^L - 1,$$

and releases with synchronous probability $p(j) = P(Y_i = 1 \mid X_i = 1, j)$ and asynchronous probability $q(j) = P(Y_i = 1 \mid X_i = 0, j)$, with $p(j), q(j) \in (0,1)$. Short-term depression is encoded by $p(j), q(j)$ decreasing after releases and recovering toward defaults $p_0, q_0$ in quiescent intervals. The states form an ergodic Markov chain on $2^L$ states with stationary distribution $(\pi_j)$, where $\pi_j$ is the stationary probability of state $j$. The odd states $2j+1$ are the states with $Y_{i-1} = 1$.

The energy-normalized information rate $R_D^{(E)}$ of the release site is the mutual information between the input spike process $X$ and the release outcome process $Y$ divided by the total energy consumed for synaptic release. $R_0^{(E)}$ is the same quantity for the release site without depression, whose release probabilities are the constants $p(j) = p_0$ and $q(j) = q_0$ for every state $j$.

Let $h(x) = -x \log_2 x - (1-x)\log_2(1-x)$ and define the per-state rate

$$R_j = h\big(\bar\alpha\, q(j) + \alpha\, p(j)\big) - \bar\alpha\, h(q(j)) - \alpha\, h(p(j)),$$

and let $R_0 = h(\bar\alpha q_0 + \alpha p_0) - \bar\alpha h(q_0) - \alpha h(p_0)$ be its value at the default probabilities $p_0, q_0$.

**Theorem.** If each release costs one unit of energy, the energy-normalized information rate is
$$R_D^{(E)} = \frac{\sum_{j=0}^{2^L-1} R_j \pi_j}{\sum_{j=0}^{2^{L-1}-1} \pi_{2j+1}},$$
the denominator being the stationary release probability (states with $Y_{i-1} = 1$). Without depression, that is with constant $p_0, q_0$,
$$R_0^{(E)} = \frac{R_0}{\bar\alpha q_0 + \alpha p_0}.$$

## Expansion

The numerator is the mutual information rate of the release site, the stationary mean of the per-state rates $R_j$ (see [Mutual information rate of the MRO release site](mutual-information-rate-of-the-mro-release-site.md)). Normalizing by the expected number of releases per time step gives the energy-normalized rate. The consequence emphasized by the model is that depression can raise $R_D^{(E)}$ above $R_0^{(E)}$: lowering release probability right after a release mostly removes uninformative asynchronous releases.

## Sources

- M. Salmasi, A. Loebel, S. Glasauer, M. Stemmler, "Short-term synaptic depression can increase the rate of information transfer at a release site", PLoS Computational Biology 15(1) (2019) e1006666, Methods, Theorem 2 (Equation (5)) and Corollary 1, <https://doi.org/10.1371/journal.pcbi.1006666>, PMCID PMC6355030.
