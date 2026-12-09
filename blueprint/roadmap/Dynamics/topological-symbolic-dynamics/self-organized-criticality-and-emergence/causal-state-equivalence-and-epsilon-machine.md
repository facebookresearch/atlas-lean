# Causal-state equivalence and epsilon-machine representation

For a stationary finite-alphabet process $(S_t)_{t \in \mathbb{Z}}$, given by a probability measure $\mu$ on $\mathbb{Z} \to S$ over a nonempty finite alphabet $S$ that is invariant under the two-sided shift, and equipped with a Markov predictive kernel $\kappa$ from pasts to futures that is consistent with $\mu$, i.e. a version of the conditional distribution of the future given the past, and compatible with past extension: whenever $\kappa_p\{f : f_0 = a\} \ne 0$, $\kappa_{p \cdot a}$ is $\kappa_p$ conditioned on $\{f : f_0 = a\}$ and pushed forward by the left shift on futures, two past histories are **causally equivalent** if they induce the same conditional distribution over future trajectories, that is $\kappa_p = \kappa_{p'}$. Their equivalence classes form the **causal states** $\mathcal{S}$, whose symbol-labeled transitions define the unifilar $\varepsilon$-**machine**: from causal state $[p]$ on symbol $a$ the machine emits $a$ with probability $\kappa_p\{f : f_0 = a\}$ and moves deterministically to $[p \cdot a]$ when that probability is nonzero, and has no $a$-transition when it is zero.

## Definition

Let $(S_t)_{t \in \mathbb{Z}}$ be a stationary stochastic process with values in a finite nonempty alphabet $\mathcal{A}$, and write $\overleftarrow{S}_t = (\dots, S_{t-2}, S_{t-1})$ for the semi-infinite past and $\overrightarrow{S}_t = (S_t, S_{t+1}, \dots)$ for the semi-infinite future (with law $\mu$ on $\mathcal{A}^{\mathbb{Z}}$).

1. (**Causal equivalence and causal states.**) Two admissible pasts $\overleftarrow{s}, \overleftarrow{s}'$ in $\mathcal{A}^{\mathbb{Z}_{<0}}$ are **causally equivalent**, written $\overleftarrow{s} \sim_\varepsilon \overleftarrow{s}'$, if their regular conditional distributions over futures coincide:

    $$
    \mathbb{P}\bigl(\overrightarrow{S}_0 \in B \mid \overleftarrow{S}_0 = \overleftarrow{s}\bigr) = \mathbb{P}\bigl(\overrightarrow{S}_0 \in B \mid \overleftarrow{S}_0 = \overleftarrow{s}'\bigr)
    $$

    for every measurable cylinder event $B \subseteq \mathcal{A}^{\mathbb{Z}_{\ge 0}}$. The quotient map $\varepsilon : \mathcal{A}^{\mathbb{Z}_{<0}} \to \mathcal{S}$ sending each past to its equivalence class defines the **causal states** $\mathcal{S} = \mathcal{A}^{\mathbb{Z}_{<0}} / {\sim_\varepsilon}$.

2. (**Unifilar $\varepsilon$-machine transitions and statistical complexity.**) Because appending a symbol $a \in \mathcal{A}$ with positive conditional probability $\mathbb{P}(S_0 = a \mid \overleftarrow{S}_0 = \overleftarrow{s}) > 0$ preserves causal equivalence, there is a deterministic transition map $\tau(\sigma, a) = \varepsilon(\overleftarrow{s} a)$ (**unifilarity**) and symbol-labeled transition probabilities

    $$
    T_{\sigma \sigma'}^{(a)} = \mathbb{P}\bigl(S_0 = a,\, \mathcal{S}_1 = \sigma' \mid \mathcal{S}_0 = \sigma\bigr),
    $$

    defining the **$\varepsilon$-machine** of the process. When $\mathcal{S}$ is finite (or countable with finite entropy), the **statistical complexity** is the Shannon entropy of the stationary causal-state distribution:

    $$
    C_\mu = H[\mathcal{S}_0] = -\sum_{\sigma \in \mathcal{S}} \mathbb{P}(\mathcal{S}_0 = \sigma) \log_2 \mathbb{P}(\mathcal{S}_0 = \sigma).
    $$

Compare [strong lumpability](../../../Probability/markov-chains/finite-markov-chains/strong-lumpability-of-finite-markov-chains.md) for finite-state Markov coarse-grainings.

## Sources

- C. R. Shalizi and J. P. Crutchfield, ["Computational mechanics: Pattern and prediction, structure and simplicity"](https://doi.org/10.1023/A:1010388907793), *Journal of Statistical Physics* 104 (2001), no. 3–4, 817–879, Definitions 5, 8, 9, and 12 and Lemma 5.
