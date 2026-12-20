# Causal-state equivalence and epsilon-machine representation

For an alphabet $S$, a measurable space, and a kernel $\kappa$ sending each past $p : \{i < 0\} \to S$ to a measure $\kappa_p$ on futures $\{i \ge 0\} \to S$, two pasts $p, p'$ are **causally equivalent** when $\kappa_p = \kappa_{p'}$, and the equivalence classes are the **causal states**. The $\varepsilon$-**machine** of $\kappa$ on the causal states gives the symbol $a$ at the state $[p]$ the emission probability $\kappa_p\{f : f_0 = a\}$. When that probability is nonzero, the machine moves on $a$ to the state of a chosen representative past of $[p]$ extended by $a$; when it is zero, it has no $a$-transition. For a finite kernel compatible with past extension, that state is $[p \cdot a]$ ([transitions on symbols of positive probability](epsilon-machine-step-of-prob-ne-zero.md)).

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

Compare [strong lumpability](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/strong-lumpability-of-finite-markov-chains.md) for finite-state Markov coarse-grainings.

## Sources

- C. R. Shalizi and J. P. Crutchfield, ["Computational mechanics: Pattern and prediction, structure and simplicity"](https://doi.org/10.1023/A:1010388907793), *Journal of Statistical Physics* 104 (2001), no. 3–4, 817–879, Definitions 5, 8, 9, and 12 and Lemma 5.
