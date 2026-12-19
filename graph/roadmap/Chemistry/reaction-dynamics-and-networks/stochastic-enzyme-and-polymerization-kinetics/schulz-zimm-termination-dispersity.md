# Schulz-Zimm Distribution for Termination by Combination

In steady-state free-radical polymerization with constant propagation probability $p$, termination by disproportionation or transfer gives the most-probable distribution with dispersity tending to 2, while termination by combination gives a Schulz–Zimm distribution of shape 2 with dispersity $1 + p/2$, tending to $3/2$.

Model. Each growing radical, after adding a unit, adds another unit with probability $p \in [0,1)$ and stops growing with probability $1 - p$, independently of its length and history, so the length $L \ge 1$ of a radical at the moment it stops has $\mathbb{P}(L = x) = (1-p)p^{x-1}$. Under disproportionation or chain transfer, each stopped radical becomes one dead chain of length $L$. Under combination, each dead chain is formed by joining two stopped radicals whose lengths $L_1, L_2$ are independent copies of $L$, so its length is $L_1 + L_2$. Let $n_x$ be the number fraction and $w_x$ the weight fraction of dead $x$-mers, with averages $X_n = \sum_x x\, n_x$ and $X_w = \sum_x x\, w_x$.

Theorem. Under disproportionation or transfer, $n_x = (1-p)p^{x-1}$ for $x \ge 1$, and

$$
X_n = \frac{1}{1-p}, \qquad X_w = \frac{1+p}{1-p}, \qquad \frac{X_w}{X_n} = 1 + p \to 2 \quad (p \to 1^{-}).
$$

Under combination, $n_x = (x-1)(1-p)^2 p^{x-2}$ and $w_x = \tfrac12\, x(x-1)(1-p)^3 p^{x-2}$ for $x \ge 2$, so $w_x$ is proportional to $x(x-1)p^{x}$, and

$$
X_n = \frac{2}{1-p}, \qquad X_w = \frac{2+p}{1-p}, \qquad \frac{X_w}{X_n} = 1 + \frac{p}{2} \to \frac{3}{2} \quad (p \to 1^{-}).
$$

In the continuum limit $p \to 1^{-}$ with $y = (1-p)x$ held fixed, the combination weight distribution converges to the Schulz–Zimm (gamma) weight density $\tfrac12 y^2 e^{-y}$, of the form $y^{z}e^{-y}$ with Schulz–Zimm parameter $z = 2$ (number density proportional to $y e^{-y}$), whose dispersity is exactly $(z+1)/z = 3/2$.

## Context

These formulas explain the characteristic dispersities 2 and 1.5 of conventional free-radical polymers and allow the dominant termination mode to be read off from measured molecular-weight distributions.

## Depends on

- [Flory–Schulz Most-Probable Molecular-Weight Distribution](flory-schulz-most-probable-distribution.md)

## Proof depends on

- [Flory–Schulz Most-Probable Molecular-Weight Distribution](flory-schulz-most-probable-distribution.md)

## Expansion

The disproportionation case is the geometric law of the linked page. For combination, the law of $L_1 + L_2$ is the convolution $\sum_{k=1}^{x-1}(1-p)^2 p^{x-2} = (x-1)(1-p)^2p^{x-2}$, a negative binomial law, with mean $2/(1-p)$ and second moment $\mathrm{Var} + \text{mean}^2 = 2p/(1-p)^2 + 4/(1-p)^2$, giving $X_w = \mathbb{E}(L_1+L_2)^2/\mathbb{E}(L_1+L_2) = (2+p)/(1-p)$. The weight fraction is $x n_x/X_n$, and the continuum limit follows from $(1-p)^{-1}w_{\lfloor y/(1-p) \rfloor} \to \tfrac12 y^2 e^{-y}$ using $p^{y/(1-p)} \to e^{-y}$. Prerequisites are convolutions of geometric laws, moments of the negative binomial distribution, and convergence of rescaled lattice densities; the steady-state and random-pairing hypotheses are modelling assumptions made explicit above.

## Sources

- G. V. Schulz, Über die Kinetik der Kettenpolymerisationen. V., Z. Phys. Chem. B 43 (1939), 25-46. [doi:10.1515/zpch-1939-4304](https://doi.org/10.1515/zpch-1939-4304)
- B. H. Zimm, Apparatus and methods for measurement and interpretation of the angular variation of light scattering; preliminary results on polystyrene solutions, J. Chem. Phys. 16 (1948), 1099-1116. [doi:10.1063/1.1746740](https://doi.org/10.1063/1.1746740)
