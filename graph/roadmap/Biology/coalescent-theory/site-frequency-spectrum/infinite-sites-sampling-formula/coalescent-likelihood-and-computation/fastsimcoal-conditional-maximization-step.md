# A fastsimcoal2 conditional-maximization step

**Definition (Excoffier et al., Methods, “Maximizing the likelihood”).** Let $d$ be the positive integer number of demographic parameters, $\Theta\subseteq\mathbb R^d$ their admissible parameter space, $\theta=(\theta_1,\ldots,\theta_d)\in\Theta$ the current vector, and $\widehat{\mathrm{CL}}\colon\Theta\to[0,\infty)$ the simulation-estimated composite likelihood. For a coordinate $j\in\{1,\ldots,d\}$, write $\theta^{(j,t)}=(\theta_1,\ldots,\theta_{j-1},t,\theta_{j+1},\ldots,\theta_d)$ for the vector with coordinate $j$ replaced by $t$. Holding the other coordinates fixed gives the feasible slice

$$
I_j(\theta)=\{t\in\mathbb R:\theta^{(j,t)}\in\Theta\}.
$$

If the one-dimensional maximum is attained, the exact coordinate-maximization step selects

$$
t^*\in\operatorname*{arg\,max}_{t\in I_j(\theta)}\widehat{\mathrm{CL}}\bigl(\theta^{(j,t)}\bigr),\qquad
\theta'=\theta^{(j,t^*)}=(\theta_1,\ldots,\theta_{j-1},t^*,\theta_{j+1},\ldots,\theta_d).
$$

This exact step specifies the optimization target. In fastsimcoal2, the authors report using a derivative-free Brent search on the one-variable criterion; the numerical search is not an exact maximization oracle.

## Depends on

- [Simulation-based composite likelihood of the site frequency spectrum](../../expected-site-frequency-spectrum/simulation-based-sfs-composite-likelihood.md)

## Sources

- L. Excoffier, I. Dupanloup, E. Huerta-Sánchez, V. C. Sousa and M. Foll, Robust demographic inference from genomic and SNP data, PLoS Genet. 9 (2013), e1003905, Methods, “Maximizing the likelihood,” pp. 10–11. <https://doi.org/10.1371/journal.pgen.1003905>
