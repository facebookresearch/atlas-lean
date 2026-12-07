# Rate conditions for network detailed balance

For a reversible chemical reaction network with mass-action kinetics, this page asks which relations among the rate constants alone decide whether the deterministic model has reaction network detailed balance, without reference to its steady states.

**Setting.** A reversible chemical reaction network $(\mathcal S, \mathcal C, \mathcal R)$ has a finite set $\mathcal S$ of $s$ species, a finite set $\mathcal C$ of complexes $\mathbf y \in \mathbb Z^{s}_{\ge 0}$ (the $j$-th entry $y_j$ counts molecules of the $j$-th species), and a finite set $\mathcal R$ of reactions $\mathbf y \to \mathbf y'$ between complexes, such that the reverse $\mathbf y' \to \mathbf y$ of every reaction is also in $\mathcal R$. The reaction vector of $\mathbf y \to \mathbf y'$ is $\mathbf u = \mathbf y' - \mathbf y$; a reaction vector is the reaction vector of some reaction, and $\mathbf 0$ is the zero vector. With mass-action kinetics each reaction $\mathbf y \to \mathbf y'$ has a rate constant $k > 0$, and the deterministic (ODE) model on concentrations $\mathbf x \in \mathbb R^{s}_{\ge 0}$ is $\dot{\mathbf x} = \sum_{\mathbf y \to \mathbf y' \in \mathcal R} k\,\mathbf x^{\mathbf y}(\mathbf y' - \mathbf y)$, where $\mathbf x^{\mathbf y} = \prod_{j=1}^{s} x_j^{y_j}$.

For a reaction vector $\mathbf u$, let $\mathcal R(\mathbf u) = \{\mathbf y_i(\mathbf u) \xrightarrow{k_i(\mathbf u)} \mathbf y_i(\mathbf u) + \mathbf u : 1 \le i \le r(\mathbf u)\}$ be the $r(\mathbf u)$ reactions sharing that vector: $\mathbf y_i(\mathbf u)$ is the reactant complex and $k_i(\mathbf u)$ the rate constant of the $i$-th of them, so $k_1(\mathbf u), \dots, k_{r(\mathbf u)}(\mathbf u)$ are the rate constants of all $r(\mathbf u)$ of them, $k_{r(\mathbf u)}(\mathbf u)$ being that of the last. The reactions are ordered consistently: $k_i(-\mathbf u)$ is the rate constant of the reverse reaction $\mathbf y_i(\mathbf u) + \mathbf u \to \mathbf y_i(\mathbf u)$ of the reaction with rate constant $k_i(\mathbf u)$.

A reaction cycle $(\mathbf u_1, \dots, \mathbf u_c)$ is a list of $c \ge 1$ reaction vectors whose sum $\sum_i \mathbf u_i = \mathbf u_1 + \cdots + \mathbf u_c$ is $\mathbf 0$. A choice of indices assigns to each $\mathbf u_i$ an index $q(\mathbf u_i) \in \{1, \dots, r(\mathbf u_i)\}$, that is, one reaction of $\mathcal R(\mathbf u_i)$; then $k_{q(\mathbf u_i)}(\mathbf u_i)$ is the rate constant of the chosen reaction and $k_{q(\mathbf u_i)}(-\mathbf u_i)$ that of its reverse. For numbers $a_1, \dots, a_c$, $\prod_{i=1}^c a_i$ denotes their product $a_1 a_2 \cdots a_c$.

*Reaction network detailed balance* (RNDB) means there is a positive steady state of the ODE (a point $\mathbf x^* \in \mathbb R^{s}_{>0}$ with $\dot{\mathbf x} = \mathbf 0$ there) at which every reaction is balanced by its reverse, i.e. $k\,(\mathbf x^*)^{\mathbf y} = k'\,(\mathbf x^*)^{\mathbf y'}$ for each reaction $\mathbf y \xrightarrow{k} \mathbf y'$ with reverse $\mathbf y' \xrightarrow{k'} \mathbf y$.

**Theorem.** The network has RNDB iff (i) for every reaction vector $\mathbf u$, $\frac{k_1(\mathbf u)}{k_1(-\mathbf u)} = \cdots = \frac{k_{r(\mathbf u)}(\mathbf u)}{k_{r(\mathbf u)}(-\mathbf u)}$, and (ii) for every reaction cycle $(\mathbf u_1, \dots, \mathbf u_c)$ (reaction vectors with $\sum_i \mathbf u_i = \mathbf 0$) and every choice of indices $q(\mathbf u_i) \in \{1, \dots, r(\mathbf u_i)\}$, $\prod_{i=1}^c k_{q(\mathbf u_i)}(\mathbf u_i)/k_{q(\mathbf u_i)}(-\mathbf u_i) = 1$.

## Depends on

- [Mass-action vector field](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

None.

## Sources

- Badal Joshi, "A detailed balanced reaction network is sufficient but not necessary for its Markov chain to be detailed balanced", Discrete and Continuous Dynamical Systems - B 20 (2015), 1077–1105, <https://doi.org/10.3934/dcdsb.2015.20.1077>; numbering as in arXiv:1312.4196: Theorem 4.3 (Section 4).
