# Detailed Balance of Gibbs Ensemble Monte Carlo

In the two-box Gibbs ensemble, particle displacement, volume exchange and particle transfer moves with the standard Metropolis acceptance rules satisfy detailed balance with respect to the joint distribution of box occupancies, volumes and scaled positions.

Let $N\ge1$ labelled particles be distributed between two boxes in $\mathbb{R}^d$ of volumes $V_1$ and $V_2=V-V_1$ with $V>0$ fixed, and let $U_b$ be the potential energy of box $b$ as a measurable function of its particles' positions, bounded below. A state consists of the set of particles in box 1 (with $n_1$ elements, $n_2=N-n_1$), $V_1\in(0,V)$, and scaled positions $s\in[0,1)^{dN}$, actual positions being $V_b^{1/d}s_j$ for particles in box $b$. The target measure is

$$
\pi(\text{state})\propto V_1^{n_1}V_2^{n_2}\,e^{-\beta(U_1+U_2)}\,dV_1\,ds ,
$$

whose marginal on occupation numbers carries the factor $N!/(n_1!\,n_2!)$. Consider the moves:

(i) displacement of one uniformly chosen particle by a symmetric proposal within its box, accepted with probability $\min(1,e^{-\beta\Delta U})$;

(ii) volume exchange $V_1\to V_1+\delta$, $V_2\to V_2-\delta$ with $\delta$ uniform on $[-\delta_{\max},\delta_{\max}]$, scaled positions fixed, rejected if $V_1+\delta\notin(0,V)$ and otherwise accepted with probability

$$
\min\left(1,\Big(\frac{V_1+\delta}{V_1}\Big)^{n_1}\Big(\frac{V_2-\delta}{V_2}\Big)^{n_2}e^{-\beta\Delta U}\right);
$$

(iii) transfer: choose a direction with probability $1/2$; for transfer from box 1 to box 2 with $n_1\ge1$, move a uniformly chosen particle of box 1 to a uniform position in box 2 and accept with probability $\min\big(1,\frac{n_1V_2}{(n_2+1)V_1}e^{-\beta\Delta U}\big)$, and symmetrically from box 2 to box 1 with $\min\big(1,\frac{n_2V_1}{(n_1+1)V_2}e^{-\beta\Delta U}\big)$; proposals from an empty box are rejected.

Here $\Delta U$ is the change of $U_1+U_2$. Then each move kernel, and any mixture of them chosen with state-independent probabilities, is reversible with respect to $\pi$.

## Context

The Gibbs ensemble method computes vapor-liquid and liquid-liquid coexistence directly by simulating two coexisting phases in separate boxes without an interface; detailed balance is what guarantees that it samples the correct joint distribution.

## Depends on

None.

## Proof depends on

None.

## Expansion

Each move is a Metropolis-Hastings kernel, so reversibility reduces to checking that the acceptance ratio equals the target density ratio times the reverse-to-forward proposal density ratio. For displacements the proposal is symmetric and $V$ factors are unchanged; for volume moves the proposal in $(V_1,s)$ is symmetric and the target ratio is the stated volume factor times $e^{-\beta\Delta U}$. For a transfer from box 1 to box 2 the target ratio is $(V_2/V_1)e^{-\beta\Delta U}$ in labelled form, the forward proposal density is $\frac12\cdot\frac1{n_1}$ and the reverse is $\frac12\cdot\frac1{n_2+1}$, giving the stated ratio; normalizability follows from $U$ bounded below. Mixtures of reversible kernels are reversible. The prerequisites are the Metropolis-Hastings construction on general state spaces with mixed discrete and continuous coordinates, densities on disjoint unions of product spaces, and the change of variables to scaled coordinates.

## Sources

- A. Z. Panagiotopoulos, Direct determination of phase coexistence properties of fluids by Monte Carlo simulation in a new ensemble, Mol. Phys. 61 (1987) 813-826. [doi:10.1080/00268978700101491](https://doi.org/10.1080/00268978700101491)
