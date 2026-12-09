# The K-allele generator with parent-independent mutation

Let $K \ge 2$, $\theta \ge 0$ and let $\nu = (\nu_1, \ldots, \nu_K)$ be a probability vector. Parent-independent mutation at total rate $\theta/2$ to $\nu$ is the rate matrix $Q$ with $q_{ij} = \frac\theta2\nu_j$ for $i \ne j$, so that $q_{ii} = -\frac\theta2(1 - \nu_i)$: a gene mutates to type $j$ at rate $\frac\theta2\nu_j$, whatever its own type. For this $Q$ the mutation part of the drift of the [$K$-allele generator](k-allele-wright-fisher-generator.md) is, for every $x \in \Delta_{K-1}$,

$$\sum_{j=1}^K x_jq_{ji} = \frac\theta2(\nu_i - x_i), \qquad i = 1, \ldots, K,$$

so that without selection the generator acts on the restrictions to $\Delta_{K-1}$ of the twice continuously differentiable functions $f$ on $\mathbb R^K$ by

$$Lf(x) = \frac12\sum_{i,j=1}^K x_i(\delta_{ij} - x_j)\,\partial_i\partial_jf(x) + \frac\theta2\sum_{i=1}^K(\nu_i - x_i)\,\partial_if(x), \qquad x \in \Delta_{K-1}.$$

## Remarks

Griffiths and Spanò state this generator, $L = \frac12\sum_{i,j}x_i(\delta_{ij} - x_j)\partial_i\partial_j + \frac12\sum_i(\epsilon_i - \theta x_i)\partial_i$ with $\theta = |\epsilon|$, for the model in which mutation is parent-independent from type $i$ to type $j$ at rate $\frac12\epsilon_j$, $i, j = 1, \ldots, d$; it is the display with $d = K$ and $\epsilon_i = \theta\nu_i$. Barbour, Ethier and Griffiths write the same matrix, with every $\theta_j > 0$, as $\gamma_{ij} = \frac12\theta_j$ for $i \ne j$ and $\gamma_{ii} = -\frac12\sum_{j \ne i}\theta_j$, and give the domain above. Durrett calls mutation parent-independent when the rate $\mu_{ij}$ from $i$ to $j$ does not depend on $i$, and in the proof of his Theorem 8.5, for $\beta_{ij} = \beta_j$, writes twice the generator, whose first-order coefficients have the mutation terms $\sum_{j \ne i}(2\beta_ix_j - 2\beta_jx_i)$.

## Depends on

- [Generator of the K-allele Wright–Fisher diffusion with mutation and genic selection](k-allele-wright-fisher-generator.md)

## Expansion

Derived here; no cited source states the following.

- On the simplex, Durrett's mutation terms are $\sum_{j \ne i}(2\beta_ix_j - 2\beta_jx_i) = 2(\beta_i - x_i\sum_j\beta_j)$, which is twice the drift in the display when $\beta_j = \frac\theta2\nu_j$.
- For $K = 2$ and $f(x) = g(x_1)$, the display is the [Wright–Fisher generator with two-way mutation](../wright-fisher-diffusion-with-mutation/mutation-generator.md) applied to $g$ at $x_1$, with $\theta_1 = \theta\nu_1$ and $\theta_2 = \theta\nu_2$.

## Sources

- R. C. Griffiths and D. Spanò, "Diffusion processes and coalescent trees", in N. H. Bingham and C. M. Goldie (eds.), *Probability and Mathematical Genetics: Papers in Honour of Sir John Kingman*, London Mathematical Society Lecture Note Series 378, Cambridge University Press (2010), 358–379, <https://doi.org/10.1017/CBO9781139107174.017>: Section 2, equation (2.12) and the sentence after it. Section and equation numbers as in arXiv:1003.4650v1, <https://arxiv.org/abs/1003.4650>.
- A. D. Barbour, S. N. Ethier and R. C. Griffiths, "A transition function expansion for a diffusion model with selection", *Annals of Applied Probability* 10 (2000), 123–162, <https://doi.org/10.1214/aoap/1019737667>: Section 1, (1.2) and (1.3), and the domain of the generator stated after (1.2).
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>: Section 8.1.2, the definition after Theorem 8.4, p. 318, and Theorem 8.5 with its proof, p. 320. Read in the copy of the second edition on R. Durrett's web page, whose chapter and page numbers match the published edition.
