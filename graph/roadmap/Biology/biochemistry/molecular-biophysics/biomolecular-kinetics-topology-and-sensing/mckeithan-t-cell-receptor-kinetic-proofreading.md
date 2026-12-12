# McKeithan theorem: kinetic proofreading amplifies T-cell receptor ligand discrimination geometrically in the number of steps

In McKeithan's kinetic proofreading model, a receptor-ligand complex must pass N modification steps before signalling, and since it can dissociate from every step, the steady-state signalling fraction is a power of a single-step probability, amplifying ligand discrimination.

Let ligand $L$ and receptor $R$ bind with rate constant $k_1>0$ to form $C_0$, let $C_{i-1}\to C_i$ at rate $k_p>0$ for $1\le i\le N$, and let every complex $C_i$ dissociate to $L+R$ at the same rate $k_{-1}>0$, with mass-action kinetics. Only $C_N$ signals. Let $(C_0^*,\dots,C_N^*)$ be a steady state with positive total complex.

**Theorem (McKeithan, 1995).** Under the hypotheses above, the steady-state fraction of complexes in the signalling state is the $N$-th power of the probability of advancing one step before dissociating:

$$
\frac{C_N^{*}}{\sum_{i=0}^{N}C_i^{*}}=\Bigl(\frac{k_p}{k_p+k_{-1}}\Bigr)^{N}.
$$

For two ligands with off-rates $k_{-1}<k_{-1}'$ the ratio of signalling fractions is $\bigl((k_p+k_{-1}')/(k_p+k_{-1})\bigr)^N$, the single-step ratio raised to the power $N$; the price is a delay of order $N/k_p$ and a smaller signalling fraction.

## Depends on

- [One-step mass-action ligand-binding model](../../../../Biology/biochemistry/molecular-foundations/ligand-binding-equilibria/one-step-mass-action-binding-model.md)

## Proof depends on

- [One-step mass-action ligand-binding model](../../../../Biology/biochemistry/molecular-foundations/ligand-binding-equilibria/one-step-mass-action-binding-model.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The linear proofreading chain of receptor-ligand complexes.
2. Steady-state balance $k_pC_{i-1}^*=(k_p+k_{-1})C_i^*$ for $1\le i<N$ and $k_pC_{N-1}^*=k_{-1}C_N^*$.
3. Summation of the geometric profile and the signalling fraction.
4. Discrimination ratio between ligands, delay and trade-offs.

## Sources

- [T. W. McKeithan, *Kinetic proofreading in T-cell receptor signal transduction*, Proceedings of the National Academy of Sciences USA 92(11) (1995), 5042-5046.](https://doi.org/10.1073/pnas.92.11.5042)
