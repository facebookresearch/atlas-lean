# Agazzi–Dembo–Eckmann Large-Deviation Principle for Reaction Networks

For mass-action stochastic reaction networks in the large-volume scaling, the concentration paths obey a sample-path large-deviation principle with a Legendre-transform action, even when propensities vanish on the boundary of the orthant, and this yields Freidlin–Wentzell exit-time asymptotics.

Consider a reaction network with $d$ species and reactions $j = 1, \dots, M$ with reactant complexes $y_j \in \mathbb{Z}_{\ge 0}^d$, state-change vectors $\nu_j \in \mathbb{Z}^d$, and rate constants $k_j > 0$. For volume $V \ge 1$ let $N^V(t) \in \mathbb{Z}_{\ge 0}^d$ be the continuous-time Markov chain of molecule counts in which reaction $j$ fires at rate $V \lambda_j^V(N/V)$ and changes the state by $\nu_j$, where the rescaled propensities converge uniformly on compact subsets of $[0,\infty)^d$ to the mass-action rates

$$
\lambda_j(x) = k_j \prod_{i=1}^{d} x_i^{(y_j)_i}, \qquad x \in [0,\infty)^d .
$$

Let $X^V = N^V/V$ with $X^V(0) = x_0^V \to x_0$. Define the Hamiltonian and Lagrangian

$$
H(x,\theta) = \sum_{j=1}^{M} \lambda_j(x)\bigl(e^{\langle \theta, \nu_j \rangle} - 1\bigr), \qquad L(x,\beta) = \sup_{\theta \in \mathbb{R}^d} \bigl(\langle \theta, \beta \rangle - H(x,\theta)\bigr),
$$

and, for $T > 0$ and $\varphi : [0,T] \to [0,\infty)^d$,

$$
I_{x_0,T}(\varphi) = \int_0^T L\bigl(\varphi(t), \dot\varphi(t)\bigr)\, dt
$$

if $\varphi$ is absolutely continuous with $\varphi(0) = x_0$, and $I_{x_0,T}(\varphi) = +\infty$ otherwise.

Theorem. Assume the confinement and boundary hypotheses of Agazzi, Dembo and Eckmann: the trajectories of $X^V$ remain, with super-exponentially high probability, in a compact set $K \subset [0,\infty)^d$ (for example when the network conserves a strictly positive linear combination of the species), and the network satisfies their topological accessibility condition guaranteeing that from every boundary point of the orthant the dynamics can enter the relative interior of the face it lies on and is not trapped on lower-dimensional faces except at genuinely absorbing states. Then for every $T > 0$ the laws of $X^V$ on the Skorokhod space $D([0,T];\mathbb{R}^d)$ satisfy a large-deviation principle with speed $V$ and good rate function $I_{x_0,T}$: for closed sets $F$ and open sets $G$,

$$
\limsup_{V \to \infty} \frac{1}{V} \log \mathbb{P}(X^V \in F) \le -\inf_{\varphi \in F} I_{x_0,T}(\varphi), \qquad \liminf_{V \to \infty} \frac{1}{V} \log \mathbb{P}(X^V \in G) \ge -\inf_{\varphi \in G} I_{x_0,T}(\varphi).
$$

Moreover, under the same hypotheses, the Freidlin–Wentzell theory holds: for an attractor $A$ of the mass-action rate equation $\dot x = \sum_j \nu_j \lambda_j(x)$ with quasipotential $W(x) = \inf\{ I_{a,T}(\varphi) : a \in A, \ T > 0, \ \varphi(T) = x \}$, the exit time $\tau^V$ from a suitable domain of attraction $D$ satisfies $V^{-1} \log \tau^V \to \inf_{x \in \partial D} W(x)$ in probability.

## Context

The result supplies the rigorous foundation for non-equilibrium potentials and exponentially long switching times between attractors of stochastic chemical networks, extending the classical Freidlin–Wentzell framework, which requires rates bounded away from zero and Lipschitz logarithms, to mass-action kinetics with boundary degeneracies.

## Depends on

None.

## Proof depends on

None.

## Expansion

The upper bound follows the Feng–Kurtz or Dupuis–Ellis exponential-martingale method: exponential tightness from confinement, then local estimates using the martingales $\exp(V\langle\theta, X^V\rangle - V\int H\,dt)$. The lower bound in the interior uses a change of measure to tilted jump rates that make a smooth path typical, with the relative entropy giving $\int L\,dt$; the boundary difficulty, where $\lambda_j \to 0$ and $L$ becomes infinite in some directions, is handled by showing that any finite-cost path can be approximated by paths that leave the boundary immediately, at arbitrarily small extra cost, using the accessibility condition. Needed prerequisites are the abstract large-deviation machinery (exponential tightness, contraction principle, Dawson–Gärtner or Puhalskii projective limits), convex duality for $H$ and $L$, and the Freidlin–Wentzell construction of quasipotentials and exit-time asymptotics from the finite-horizon principle.

## Sources

- A. Agazzi, A. Dembo and J.-P. Eckmann, Large deviations theory for Markov jump models of chemical reaction networks, Ann. Appl. Probab. 28 (2018) 1821–1855. [doi:10.1214/17-aap1344](https://doi.org/10.1214/17-aap1344)
