# Non-emptiness of Gamma-hat at deficiency one

This page looks at the Shinar–Feinberg setting: a mass-action system of deficiency one with two non-terminal complexes. It asks whether the set $\hat\Gamma_{ij}(\kappa)$, from which linear constrained integrators are built, is non-empty in this setting.

Let a mass-action system have $d$ species, $m$ complexes $y_1,\dots,y_m \in \mathbb{Z}_{\ge 0}^d$ collected as the columns of $Y \in \mathbb{R}^{d\times m}$, and rate constants $\kappa$ with Laplacian $A(\kappa) \in \mathbb{R}^{m \times m}$, so that $\dot x = Y A(\kappa) \Lambda(x)$ with $\Lambda_k(x) = x^{y_k}$. Here $x^{y} = \prod_{l=1}^d x_l^{y_l}$. The number $\kappa_{kl} > 0$ is the rate constant of the reaction $y_k \to y_l$, and $\kappa_{kl} = 0$ if there is no such reaction. The Laplacian has entries $A(\kappa)_{kl} = \kappa_{lk}$ for $k \ne l$ and $A(\kappa)_{kk} = -\sum_{l} \kappa_{kl}$. A steady state is a vector $c \in \mathbb{R}^d_{\ge 0}$ with $Y A(\kappa)\Lambda(c) = 0$.

The reaction graph has the complexes as nodes and one directed edge $y_k \to y_l$ for each reaction. Its connected components are the linkage classes, and $\ell$ is their number. A terminal strong component is a set $\mathcal{T}$ of complexes such that every complex reached by a directed path from a complex of $\mathcal{T}$ lies in $\mathcal{T}$, and any two distinct complexes of $\mathcal{T}$ are joined by directed paths in both directions. A complex is terminal if it lies in a terminal strong component, and non-terminal otherwise. The stoichiometric subspace is $S = \operatorname{span}\{y_l - y_k : y_k \to y_l \text{ is a reaction}\}$, and the deficiency is $\delta = m - \ell - \dim S$.

For complexes $y_i, y_j$ define

$$
\Gamma_{ij}(\kappa) = \big\{ \gamma \in \mathbb{R}^{d+1} : \big(A(\kappa)^\top Y^\top \,\big|\, e_i\big)\,\gamma = e_j \big\},
$$

where $e_n$ is the $n$th canonical basis vector of $\mathbb{R}^m$ and $(M\,|\,v)$ is the matrix $M$ with the column $v$ added on the right. Let $\hat\Gamma_{ij}(\kappa)$ be the projection of $\Gamma_{ij}(\kappa)$ onto the first $d$ coordinates. A function $\phi$ is a *constrained integrator* for the output $x^{y_j - y_i}$ with set point $\bar q$ if $\frac{d}{dt}\phi(x(t)) = r(x(t))\,(x(t)^{y_j-y_i} - \bar q)$ for some function $r$. It is a *linear* constrained integrator if $\phi(x) = \sum_{k=1}^d \beta_k x_k$ for some real coefficients $\beta_1,\dots,\beta_d$.

**Theorem.** If $y_i$ and $y_j$ are distinct non-terminal complexes, the deficiency is $1$, and a steady state with $c^{y_i} \ne 0$ exists (the Shinar–Feinberg setting), then $\hat\Gamma_{ij}(\kappa) \ne \emptyset$, so a linear constrained integrator exists.

## Sources

- Daniele Cappelletti, Ankit Gupta and Mustafa Khammash, *A hidden integral structure endows Absolute Concentration Robust systems with resilience to dynamical concentration disturbances*, arXiv:1910.05531, Theorem D.1 (Appendix D). <https://doi.org/10.48550/arXiv.1910.05531> Published version: Journal of The Royal Society Interface 17 (2020) 20200437, <https://doi.org/10.1098/rsif.2020.0437>.
