# Well-posedness of the infinite-variant SIR model

This page concerns an SIR epidemic model in which countably many pathogen variants compete for one host population. It answers whether the system of infinitely many equations has solutions for all time, whether they are unique, and how they depend on the initial data.

**Model.** A host population with susceptibles $S(t)$ is infected by countably many pathogen variants $n \in \mathbb{N}$ with infected densities $I_n(t)$:

$$S'(t) = \Lambda - \theta S(t) - \sum_{k\ge0}\beta_k S(t) I_k(t), \qquad I_n'(t) = \beta_n S(t) I_n(t) - \gamma_n I_n(t),$$

with $S(0) = S_0 > 0$ and $(I_n(0)) = (I^0_n) \in \ell^1_+$. Here $\ell^1_+$ is the set of non-negative summable real sequences, with the norm $\|(a_n)\|_{\ell^1} = \sum_n |a_n|$. $\Lambda, \theta > 0$ are recruitment and natural death, and $0 < \beta_0 \le \beta_n \le \beta^\infty$, $0 < \gamma_0 \le \gamma_n \le \gamma^\infty$ are the transmission and recovery rates of variant $n$ (no mutation between variants). $C^1([0,\infty); \mathbb{R}\times\ell^1_+)$ is the set of continuously differentiable maps $t \mapsto (S(t), (I_n(t)))$ from $[0,\infty)$ into $\mathbb{R}\times\ell^1$ that take values in $\mathbb{R}\times\ell^1_+$.

**Proposition.** The system has a unique global classical solution in $C^1([0,\infty); \mathbb{R}\times\ell^1_+)$ depending continuously on the initial data.

## Sources

- Jean-Baptiste Burie, Arnaud Ducrot and Quentin Griette, "Asymptotic behavior of an epidemic model with infinitely many variants", Journal of Mathematical Biology 87 (2023), 40, <https://doi.org/10.1007/s00285-023-01975-9>; numbering as in arXiv:2305.05699: Proposition 2.4.
