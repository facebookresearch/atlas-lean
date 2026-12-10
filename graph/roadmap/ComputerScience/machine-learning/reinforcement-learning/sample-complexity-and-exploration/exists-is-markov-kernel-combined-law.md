# Laws of a linear combination of base kernels form a Markov kernel

Let $\mathcal{S}$,
$\mathcal{A}$ and $\Omega$ be measurable spaces and $K, d \in \mathbb{N}$, let
$\nu^1, \dots, \nu^K$ be Markov kernels from $\mathcal{S} \times \mathcal{A}$ to $\Omega$, let
$\phi : \mathcal{S} \times \mathcal{A} \to \Delta_{d-1}$ be a feature map into the probability
simplex whose coordinates $\phi_j$ are measurable and let $W \in [0,1]^{K \times d}$ have columns
summing to $1$. Then $(s, a) \mapsto \sum_{k} [W\phi(s, a)]_k \, \nu^k(\cdot \mid s, a)$ is a
Markov kernel from $\mathcal{S} \times \mathcal{A}$ to $\Omega$.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1, Section 2, which calls the transition law a transition kernel with no measurability stated, and Definition 2.1; the source does not state this.
