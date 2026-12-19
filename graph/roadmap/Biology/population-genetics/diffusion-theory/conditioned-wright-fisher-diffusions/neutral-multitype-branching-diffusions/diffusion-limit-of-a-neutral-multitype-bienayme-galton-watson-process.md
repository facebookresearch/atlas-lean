# Diffusion limit of a neutral multitype Bienaymé–Galton–Watson process

**Model.** In a Bienaymé–Galton–Watson process with generations $\tau = 0, 1, 2, \dots$, the numbers of offspring per individual per generation are independent copies of a random variable $S$ with $\Pr(S = 0) > 0$, $\mathbb E[S] = \lambda$ and $\operatorname{Var}(S) = \sigma^2$ finite. The population is divided into $d$ types with counts $\mathbf Y(\tau) = (Y_1(\tau), \dots, Y_d(\tau))$ and total $Y(\tau)$, and each offspring of a type-$i$ parent has type $j$ with probability $r_{ij}$, independently for each offspring, where $r_{ij} \ge 0$ and $\sum_j r_{ij} = 1$. Time and population are scaled as $t = \sigma^2\tau/Y(0)$ and $\widetilde{\mathbf X}(t) = \mathbf Y(\lfloor\tau\rfloor)/Y(0)$.

**Theorem (diffusion limit).** Let $Y(0) \to \infty$, $\lambda \to 1$, $\sigma^2$ fixed and $r_{ij} \to 0$ for $i \ne j$, in such a way that $\alpha = Y(0)\log\lambda/\sigma^2$ and $\gamma_{ij} = Y(0)(r_{ij} - \delta_{ij})/\sigma^2$ remain fixed, with $(\gamma_{ij})$ an irreducible rate matrix. The neutral multitype branching diffusion $\mathbf X(t)$ on $\mathbb R_+^d$ with generator

$$\mathcal L = \frac12\sum_{i=1}^d x_i\partial_{x_i}^2 + \alpha\sum_{i=1}^d x_i\partial_{x_i} + \sum_{i,j=1}^d \gamma_{ji}x_j\partial_{x_i}$$

is then the diffusion limit of $\widetilde{\mathbf X}$, in the sense of Kimura (see Remarks): it is the diffusion limit of a Bienaymé–Galton–Watson process with offspring mean $\lambda \to 1$ in which each offspring of a type-$i$ parent has type $j$ with probability $r_{ij}$, with $\alpha = Y(0)\log\lambda/\sigma^2$ and $\gamma_{ij} = Y(0)(r_{ij} - \delta_{ij})/\sigma^2$.

## Remarks

Burden and Griffiths refer to Burden and Wei for a derivation of the forward equation (Section 2). The diffusion limit (Section 1).

## Sources

- Conrad J. Burden and Robert C. Griffiths, "The stationary and quasi-stationary properties of neutral multi-type branching process diffusions", *Stochastic Models* 39 (2023), 185–218, <https://doi.org/10.1080/15326349.2022.2083167>. Numbering as in the preprint arXiv:2107.13197v3, <https://arxiv.org/abs/2107.13197v3>: Section 2 (Eqs. (1)–(3)).
