# Martingale measures tested by bounded continuous strategies

In the notation of [model-independent arbitrage with traded options](model-independent-arbitrage-with-traded-options.md), a probability measure $\pi$ on $\mathbb R_+^T$ under which every $S_t$ has finite first moment is a martingale measure if and only if $\int (\Delta \cdot x)_T\,d\pi(x) = 0$ for every trading strategy $\Delta$ whose functions $\Delta_t$ are continuous and bounded.

## Depends on

- [Model-independent arbitrage with traded options](model-independent-arbitrage-with-traded-options.md)

## Proof route

The martingale property says that $\int h(x_1, \dots, x_t)(x_{t+1} - x_t)\,d\pi = 0$ for every bounded Borel $h$ on $\mathbb R_+^t$ and every $t < T$, which gives the forward direction with $h = \Delta_t$. For the converse, the finite measure $B \mapsto \int 1_B(x_1, \dots, x_t)\,|x_{t+1} - x_t|\,d\pi$ on $\mathbb R_+^t$ lets one approximate an indicator $1_B$ by bounded continuous functions in $L^1$ of that measure, and the integrals pass to the limit.

## Sources

- B. Acciaio, M. Beiglböck, F. Penkner and W. Schachermayer, "A model-free version of the fundamental theorem of asset pricing and the super-replication theorem", *Mathematical Finance* 26(2):233–251, 2016, <https://doi.org/10.1111/mafi.12060>, read from the copy that the second author links for this article on his publication page <https://www.mat.univie.ac.at/~mathias/> (file RFTAP_CORR_18_03.pdf): Section 2, the characterization (2.7) of martingale measures.
- M. Beiglböck, P. Henry-Labordère and F. Penkner, "Model-independent bounds for option prices: a mass transport approach", *Finance and Stochastics* 17(3):477–501, 2013, <https://doi.org/10.1007/s00780-013-0205-8>, read from the copy that the first author links for this article on his publication page <https://www.mat.univie.ac.at/~mathias/> (file BHLP_05_21.pdf): Lemma 2.3, for couplings with fixed marginals.
