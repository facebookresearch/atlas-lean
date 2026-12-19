# Sontag theorem: the McKeithan kinetic proofreading model of T-cell receptor signalling is globally stable with a unique equilibrium

The McKeithan kinetic proofreading network of T-cell receptor signalling has, for all positive rate constants, exactly one positive equilibrium in each stoichiometric class, and it is globally asymptotically stable relative to that class.

Let ligand $L$ and receptor $R$ form complexes $C_0,\dots,C_N$ by the McKeithan mechanism: $L+R\rightleftharpoons C_0$ with rates $k_1,k_{-1}$, $C_{i-1}\to C_i$ with rate $k_p$ for $1\le i\le N$, and $C_i\to L+R$ with rate $k_{-1}$ for $1\le i\le N$, all positive, with mass-action kinetics and conserved totals $L+\sum_iC_i=L_T>0$ and $R+\sum_iC_i=R_T>0$.

**Theorem (Sontag, 2001).** Under the hypotheses above, for all positive rate constants and totals, the system has exactly one equilibrium $z^*$ in the interior of each stoichiometric class, and every solution starting in that class converges to it:

$$
z(0)\in\mathcal S_{L_T,R_T}\ \implies\ z(t)\to z^{*}(L_T,R_T)\quad(t\to\infty),\qquad z^{*}\ \text{unique and Lyapunov stable}.
$$

The network is weakly reversible with deficiency zero ($N+2$ complexes, one linkage class, stoichiometric subspace of dimension $N+1$), so the deficiency-zero theorem gives existence, uniqueness and local asymptotic stability; the source proves global asymptotic stability within each class. The equilibrium signalling fraction is the proofreading formula on the McKeithan page.

## Depends on

- [McKeithan theorem: kinetic proofreading amplifies T-cell receptor ligand discrimination geometrically in the number of steps](../../../biochemistry/molecular-biophysics/biomolecular-kinetics-topology-and-sensing/mckeithan-t-cell-receptor-kinetic-proofreading.md)

## Proof depends on

- [Deficiency-zero theorem, weakly reversible case](../../../../Biology/systems-biology/reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/exists-unique-equilibrium.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The McKeithan network, its complexes, conservation laws and stoichiometric classes.
2. Deficiency computation, weak reversibility and the deficiency-zero theorem.
3. Global asymptotic stability relative to each class, excluding boundary attractors by positivity of totals.
4. Consequences for the steady-state signalling fraction.

## Sources

- [E. D. Sontag, *Structure and stability of certain chemical networks and applications to the kinetic proofreading model of T-cell receptor signal transduction*, IEEE Transactions on Automatic Control 46(7) (2001), 1028-1047.](https://doi.org/10.1109/9.935056)
