# In linear MDPs, spectral coverage bounds the Bellman-consistent coefficient

Let $M$ be a Markov decision process with finitely many states $S$ and actions $A$, let $\gamma$
be a real number and $\pi$ a stochastic policy, and let $\phi : S \times A \to \mathbb{R}^d$ be a
feature map in which $M$ is linear: $P(s' \mid s, a) = \phi(s, a)^{\mathsf T} \psi(s')$ and
$r(s, a) = \phi(s, a)^{\mathsf T} \theta$ for some $\psi : S \to \mathbb{R}^d$ and
$\theta \in \mathbb{R}^d$. Let $\mathcal{F}$ be a class of linear functions
$(s, a) \mapsto \phi(s, a)^{\mathsf T} w$ (`linearQClass`) and $\mu$ a distribution on
$S \times A$ with feature covariance
$\Sigma_\mu = \Phi^{\mathsf T} \operatorname{diag}(\mu)\, \Phi
= \sum_{(s, a)} \mu(s, a)\, \phi(s, a) \phi(s, a)^{\mathsf T}$, the weighted Gram matrix
(`weightedGram`) of the matrix $\Phi$ whose rows are the features $\phi(s, a)$. Suppose that every
point of the spectrum of $\Sigma_\mu$, a symmetric matrix whose spectrum is the set of its
eigenvalues, is at least $\kappa > 0$, and that $\lVert \phi(s, a) \rVert_2^2 \le B$ for all
$(s, a)$. Then for every distribution $\nu$ on $S \times A$,

$$
\mathscr{C}(\nu; \mu, \mathcal{F}, \pi) \le \frac{B}{\kappa}.
$$

## Sources

- T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism for Offline Reinforcement Learning*, NeurIPS 2021, arXiv:2106.06926v6: Section 2 remarks after Definition 1 that in linear MDPs boundedness of the coefficient for all admissible $\nu$ follows from the standard coverage assumption on the spectrum of the feature covariance under $\mu$, and Section 3.1, Definition 2, takes $\mathcal{F}$ linear in the features, with $\lVert \phi(s, a) \rVert_2 \le 1$. The source does not state the bound $B / \kappa$.
