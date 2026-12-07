# RNDB equals MCDB with one reaction per vector

For a reversible mass-action network in which no two reactions share a reaction vector, this page compares reaction network detailed balance of the ODE model with Markov chain detailed balance of the stochastic model.

**Setting.** A reversible chemical reaction network $(\mathcal S, \mathcal C, \mathcal R)$ has a finite set $\mathcal S$ of $s$ species, a finite set $\mathcal C$ of complexes $\mathbf y \in \mathbb Z^{s}_{\ge 0}$, and a finite set $\mathcal R$ of reactions $\mathbf y \to \mathbf y'$ between complexes, such that the reverse $\mathbf y' \to \mathbf y$ of every reaction is also in $\mathcal R$. The reaction vector of $\mathbf y \to \mathbf y'$ is $\mathbf u = \mathbf y' - \mathbf y$; a reaction vector is the reaction vector of some reaction. For a reaction vector $\mathbf u$, $r(\mathbf u)$ is the number of reactions in $\mathcal R$ whose reaction vector is $\mathbf u$. With mass-action kinetics each reaction $\mathbf y \to \mathbf y'$ has a rate constant $k > 0$.

The deterministic (ODE) model on concentrations $\mathbf x \in \mathbb R^{s}_{\ge 0}$ is $\dot{\mathbf x} = \sum_{\mathbf y \to \mathbf y' \in \mathcal R} k\,\mathbf x^{\mathbf y}(\mathbf y' - \mathbf y)$, where $\mathbf x^{\mathbf y} = \prod_{j=1}^{s} x_j^{y_j}$. *Reaction network detailed balance* (RNDB) means there is a positive steady state of the ODE (a point $\mathbf x^* \in \mathbb R^{s}_{>0}$ with $\dot{\mathbf x} = \mathbf 0$ there) at which every reaction is balanced by its reverse, i.e. $k\,(\mathbf x^*)^{\mathbf y} = k'\,(\mathbf x^*)^{\mathbf y'}$ for each reaction $\mathbf y \xrightarrow{k} \mathbf y'$ with reverse $\mathbf y' \xrightarrow{k'} \mathbf y$.

The stochastic mass-action model is the continuous-time Markov chain (CTMC) on states $x \in \mathbb Z^{s}_{\ge 0}$ (molecule counts) in which each reaction $\mathbf y \xrightarrow{k} \mathbf y'$ moves $x$ to $x + \mathbf y' - \mathbf y$ at rate $k\,(x)_{\mathbf y}$, with the falling factorial $(x)_{\mathbf y} = \prod_{j=1}^{s} x_j(x_j - 1)\cdots(x_j - y_j + 1)$ (a factor with $y_j = 0$ equals 1). For states $x \ne y$, $q(x,y)$ is the sum of these rates over the reactions with reaction vector $y - x$, and $0$ if there is none. An irreducible class is a maximal set of states each of which reaches every other through transitions of positive rate. *Markov chain detailed balance* (MCDB) means the CTMC on each irreducible class satisfies $\pi(x)q(x,y) = \pi(y)q(y,x)$ for all states $x, y$ of the class, for some positive function $\pi$ on the class.

**Theorem.** Let the network be reversible with mass-action kinetics. If $r(\mathbf u) = 1$ for every reaction vector, RNDB and MCDB are equivalent.

## Depends on

- [Mass-action vector field](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [Rate conditions for network detailed balance](rate-conditions-for-network-detailed-balance.md)

## Expansion

When each reaction vector belongs to a single reaction, distinct transitions of the chain correspond to distinct reactions and the two cycle conditions coincide.

## Sources

- Badal Joshi, "A detailed balanced reaction network is sufficient but not necessary for its Markov chain to be detailed balanced", Discrete and Continuous Dynamical Systems - B 20 (2015), 1077–1105, <https://doi.org/10.3934/dcdsb.2015.20.1077>; numbering as in arXiv:1312.4196: Theorem 5.9 (Section 5).
