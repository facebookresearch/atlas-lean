# MCDB without RNDB for 2A ⇌ A + B ⇌ 2B

This page compares the two notions of detailed balance, one for the ODE model and one for the Markov chain model, on a small reversible mass-action network with two species and two pairs of reactions that share one reaction vector.

**Setting.** The network has two species $A$ and $B$, the complexes $2A$, $A + B$ and $2B$, and the four reactions $2A \to A + B$, $A + B \to 2A$, $A + B \to 2B$ and $2B \to A + B$, written $2A \underset{k_{-2}}{\overset{k_2}{\rightleftharpoons}} A + B \underset{k_{-3}}{\overset{k_3}{\rightleftharpoons}} 2B$: with mass-action kinetics the positive rate constants are $k_2$ for $2A \to A + B$, $k_{-2}$ for $A + B \to 2A$, $k_3$ for $A + B \to 2B$ and $k_{-3}$ for $2B \to A + B$.

The deterministic (ODE) model on concentrations $(c_A, c_B) \in \mathbb R^{2}_{\ge 0}$ runs these reactions at rates $k_2 c_A^2$, $k_{-2} c_A c_B$, $k_3 c_A c_B$ and $k_{-3} c_B^2$. *Reaction network detailed balance* (RNDB) means there is a positive steady state $(c_A^*, c_B^*)$ of the ODE at which every reaction is balanced by its reverse: $k_2 (c_A^*)^2 = k_{-2} c_A^* c_B^*$ and $k_3 c_A^* c_B^* = k_{-3} (c_B^*)^2$.

The stochastic mass-action model is the continuous-time Markov chain (CTMC) on states $(a, b) \in \mathbb Z^{2}_{\ge 0}$ (molecule counts of $A$ and $B$) with transition rates $q((a,b),(a-1,b+1)) = k_2\,a(a-1) + k_3\,ab$ and $q((a,b),(a+1,b-1)) = k_{-2}\,ab + k_{-3}\,b(b-1)$, and $q(x,y) = 0$ for every other pair of distinct states $x, y$. An irreducible class is a maximal set of states each of which reaches every other through transitions of positive rate. *Markov chain detailed balance* (MCDB) means the CTMC on each irreducible class satisfies $\pi(x)q(x,y) = \pi(y)q(y,x)$ for all states $x, y$ of the class, for some positive function $\pi$ on the class.

**Proposition.** For $2A \underset{k_{-2}}{\overset{k_2}{\rightleftharpoons}} A + B \underset{k_{-3}}{\overset{k_3}{\rightleftharpoons}} 2B$, RNDB requires $k_2/k_{-2} = k_3/k_{-3}$, whereas MCDB holds for all rate constants.

## Depends on

- [Mass-action vector field](../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Proof depends on

- [Rate conditions for network detailed balance](rate-conditions-for-network-detailed-balance.md)

## Expansion

RNDB is not necessary for MCDB here because the Markov chain only sees transitions between molecule counts: in the example both reactions have reaction vector $\pm(-1, 1)$, each conservation class $\{a + b = n\}$ is a line, and every birth–death chain on a line is reversible, so no rate condition is needed.

## Sources

- Badal Joshi, "A detailed balanced reaction network is sufficient but not necessary for its Markov chain to be detailed balanced", Discrete and Continuous Dynamical Systems - B 20 (2015), 1077–1105, <https://doi.org/10.3934/dcdsb.2015.20.1077>; numbering as in arXiv:1312.4196: Section 2, Network 2 and Table 1.
