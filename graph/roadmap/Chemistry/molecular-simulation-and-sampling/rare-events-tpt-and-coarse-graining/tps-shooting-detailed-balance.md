# Detailed Balance of Transition Path Sampling Shooting Moves

The transition path sampling shooting move with Metropolis-Hastings acceptance satisfies detailed balance with respect to the ensemble of reactive paths, and for time-reversible dynamics started from equilibrium the acceptance reduces to a reactivity indicator times an equilibrium density ratio at the shooting point.

Let $\Gamma$ be a measurable space with a reference measure $dx$, let $L\ge1$, and let paths be $x=(x_0,\dots,x_L)\in\Gamma^{L+1}$. Let $\rho>0$ be a probability density on $\Gamma$ and $p(x,y)>0$ a transition density, and let

$$
\mathcal P[x]=\rho(x_0)\prod_{t=0}^{L-1}p(x_t,x_{t+1}),\qquad \mathcal P_{AB}[x]=Z_{AB}^{-1}h_A(x_0)\mathcal P[x]h_B(x_L),
$$

where $h_A,h_B$ are indicators of disjoint measurable sets and $0<Z_{AB}<\infty$. A shooting move from a path $x$ with $\mathcal P_{AB}[x]>0$ chooses a slice $j\in\lbrace0,\dots,L\rbrace$ with fixed probabilities $w_j>0$, draws $x'_j$ from a positive density $g(x_j,\cdot)$, draws $x'_{t+1}$ from $p(x'_t,\cdot)$ for $t=j,\dots,L-1$, and draws $x'_{t-1}$ from a positive backward density $\bar p(x'_t,\cdot)$ for $t=j,\dots,1$. Let $q_j(x\to x')$ be the resulting proposal density, and accept with probability

$$
a_j(x\to x')=\min\Big\lbrace1,\frac{\mathcal P_{AB}[x']q_j(x'\to x)}{\mathcal P_{AB}[x]q_j(x\to x')}\Big\rbrace .
$$

(i) The resulting Markov kernel on paths is reversible (satisfies detailed balance) with respect to $\mathcal P_{AB}$, and

$$
\frac{\mathcal P_{AB}[x']q_j(x'\to x)}{\mathcal P_{AB}[x]q_j(x\to x')}=h_A(x'_0)h_B(x'_L)\frac{\rho(x'_0)g(x'_j,x_j)}{\rho(x_0)g(x_j,x'_j)}\prod_{t=0}^{j-1}\frac{p(x'_t,x'_{t+1})\bar p(x_{t+1},x_t)}{p(x_t,x_{t+1})\bar p(x'_{t+1},x'_t)} .
$$

(ii) If $\rho$ and $\bar p$ satisfy microscopic reversibility, $\rho(x)p(x,y)=\rho(y)\bar p(y,x)$ for all $x,y$, then

$$
a_j(x\to x')=h_A(x'_0)h_B(x'_L)\min\Big\lbrace1,\frac{\rho(x'_j)g(x'_j,x_j)}{\rho(x_j)g(x_j,x'_j)}\Big\rbrace .
$$

In particular, for symmetric $g$ the acceptance is the reactivity indicator times $\min\lbrace1,\rho(x'_j)/\rho(x_j)\rbrace$, a Boltzmann factor for canonical $\rho$, and if $g$ is itself reversible with respect to $\rho$ the acceptance is the indicator that the new path is reactive.

## Context

Transition path sampling generates unbiased ensembles of reactive trajectories without prior knowledge of a reaction coordinate, and is a workhorse for studying mechanisms of chemical reactions, nucleation and conformational change. Detailed balance of the shooting move is what guarantees that the sampled paths follow the true transition path ensemble.

## Depends on

None.

## Proof depends on

None.

## Expansion

For each fixed $j$ the kernel is a Metropolis-Hastings kernel with proposal density $q_j$, which is positive on both directions because $g$, $p$ and $\bar p$ are positive, so it is reversible with respect to $\mathcal P_{AB}$; the mixture over $j$ with fixed weights is then reversible as well. The ratio in (i) follows by writing $q_j(x\to x')=w_jg(x_j,x'_j)\prod_{t\ge j}p(x'_t,x'_{t+1})\prod_{t\le j}\bar p(x'_t,x'_{t-1})$ and cancelling the forward segments, which appear identically in the path weight and the proposal. Under microscopic reversibility the backward product telescopes to $\rho(x'_j)/\rho(x'_0)$ for the new path and to $\rho(x_j)/\rho(x_0)$ for the old one, giving (ii). Prerequisites: Metropolis-Hastings reversibility on general measurable spaces, mixtures of reversible kernels, and product densities on path space.

## Sources

- C. Dellago, P. G. Bolhuis, F. S. Csajka, D. Chandler, Transition path sampling and the calculation of rate constants, J. Chem. Phys. 108 (1998) 1964-1977. [doi:10.1063/1.475562](https://doi.org/10.1063/1.475562)
- P. G. Bolhuis, D. Chandler, C. Dellago, P. L. Geissler, Transition path sampling: throwing ropes over rough mountain passes, in the dark, Annu. Rev. Phys. Chem. 53 (2002) 291-318. [doi:10.1146/annurev.physchem.53.082301.113146](https://doi.org/10.1146/annurev.physchem.53.082301.113146)
