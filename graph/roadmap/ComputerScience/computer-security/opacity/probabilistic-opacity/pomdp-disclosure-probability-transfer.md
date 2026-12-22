# The two-copy reduction preserves scheduler probabilities

Let $(\mathcal A',\Phi,\mathcal O)$ be the two-copy disclosure instance of $\mathcal A$ for the Büchi or co-Büchi objective $E$. A scheduler assigns a distribution over enabled actions to each finite run ending in a state. It is observation-based if its distributions agree on histories with the same action sequence and pointwise equivalent state sequences, regardless of the transition labels. Let $\mathbb P_\tau$ denote the run law obtained by sampling from the scheduler $\tau$ and then from the system's transition law at each step. The disclosure probability under $\tau$ is the probability of the event that every infinite run with the same observer word belongs to the secret, with the comparison taken over all legal infinite runs, not only those consistent with $\tau$.

Extend an observation-based scheduler $\sigma$ on $\mathcal A$ to $\sigma'$ on $\mathcal A'$ by choosing $\alpha_\iota$ with probability one at the new initial state and using $\sigma'(j_i(h))=\sigma(h)$ for every finite run $h$ of $\mathcal A$ and $i\in\{1,2\}$, with $j_i$ applied to finite runs by the same prefix and copy operation. This extension is a bijection between the observation-based schedulers of the two processes, and for each corresponding pair,

$$
\mathrm{PrDiscl}_{\sigma'}(\Phi,\mathcal A',\mathcal O)=\mathbb P_\sigma(E).
$$

## Depends on

- [Finite POMDPs](../../../heuristic-search-and-planning/partially-observable-planning/finite-pomdps.md)
- [The two-copy disclosure instance of a POMDP](two-copy-disclosure-instance.md)

## Proof depends on

- [Disclosing runs in the two-copy instance](disclosing-runs-in-two-copies.md)

## Sources

- Béatrice Bérard, Krishnendu Chatterjee and Nathalie Sznajder, "Probabilistic Opacity for Markov Decision Processes", Information Processing Letters 115(1), 52–59 (2015), doi:10.1016/j.ipl.2014.09.001; arXiv:1407.4225v2, Definitions 6 and 8 and Section 4.2, proof of Theorem 13, p. 6.
