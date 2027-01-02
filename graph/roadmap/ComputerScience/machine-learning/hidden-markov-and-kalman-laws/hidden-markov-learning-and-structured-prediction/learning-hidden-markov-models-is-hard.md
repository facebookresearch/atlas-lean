# Mossel-Roch: learning hidden Markov models is computationally hard in general

Learning the output law of hidden Markov models with singular transition matrices is as hard as learning noisy parities, while caterpillar hidden Markov models whose transition matrices have determinants bounded below inverse-polynomially are properly PAC learnable.

**Theorem (Mossel–Roch).** Consider hidden Markov models in the phylogenetic form of the source: a caterpillar tree on $n$ leaves in which every vertex carries a state in a common finite alphabet $C$, transitions along edges are given by $|C|\times|C|$ stochastic matrices, the leaves are observed, and every vertex marginal satisfies $\pi_v(i)>n^{-\kappa_\pi}$ for all $i\in C$. (1) Learnability. For constants $\phi_d,\kappa_\pi>0$, the class of such models whose transition matrices satisfy $1\ge|\det P|>n^{-\phi_d}$ is PAC learnable: there is an algorithm that, for all $\varepsilon,\delta>0$, from independent samples of the leaf law outputs, with probability at least $1-\delta$, a model of the same form whose leaf law is within total variation $\varepsilon$ of the true one, using time and samples polynomial in $n$, $|C|$, $1/\varepsilon$ and $1/\delta$. (2) Hardness. Assuming the noisy parity conjecture (there is a noise rate $\alpha\in(0,1/2)$ for which parities under the uniform distribution are not efficiently PAC learnable with classification noise $\alpha$), there is no efficient algorithm that learns, in the sense of producing an evaluator for the output distribution, the output laws of hidden Markov models with four hidden states whose transition matrices have determinant $0$ and rank $2$.

## Expansion

For (1), Chang's spectral identity on stars of three leaves recovers transition matrices from triple-joint laws, and the determinant lower bound controls the propagation of estimation error along the caterpillar. For (2), an instance of noisy parity is encoded in a four-state HMM whose hidden states track the running parity of a secret subset, so an efficient learner with an evaluator would learn noisy parity. Unvisited states, which would not be identifiable, are excluded by the positive lower bound on the vertex marginals, not by the determinant condition. A good expansion adds pages for the caterpillar HMM model, PAC learning of distributions, Chang's spectral identity and the parity encoding.

## Depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)

## Proof depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [Hsu-Kakade-Zhang: a spectral algorithm learns hidden Markov models](spectral-algorithm-learns-hidden-markov-models.md)

## Sources

- E. Mossel, S. Roch, *Learning nonsingular phylogenies and hidden Markov models*, The Annals of Applied Probability 16(2):583-614, 2006 (numbering as in arXiv:cs/0502076v2). Section 1.1 (Theorems 1-2) and Section 1.3 (Conjecture 1 and the hardness construction). <https://doi.org/10.1214/105051606000000024>
