# Canonical energy of one Ising bond

Two labeled sites carry spins $s_1,s_2\in\{-1,+1\}$. There is one undirected bond, counted once (open ends), no external field, and energy $E=-J s_1s_2$ with fixed $J>0$. At $T>0$, put $\beta=1/(k_B T)$ with $k_B>0$. The canonical partition function and mean energy of the **whole pair** are

$$
Z=4\cosh(\beta J),\qquad U=\langle E\rangle=-J\tanh(\beta J)=-\partial_\beta\log Z.
$$

As $T\to\infty$, $U\to 0$; as $T\to0^+$, $U\to -J$. The free energy $-k_BT\log Z$ is real analytic on $T>0$: the pair has no finite-temperature thermodynamic singularity.

## Enumeration

The [finite-graph Hamiltonian](ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/hamiltonian.md) uses unit coupling. At zero field on this graph, multiply that energy by $J$; equivalently, evaluate its Boltzmann weights at inverse-temperature argument $\beta J$. Adding a wraparound bond would count a different system.

| Microstate $(s_1,s_2)$ | Energy | Weight |
|---|---:|---:|
| $(+1,+1)$ | $-J$ | $e^{\beta J}$ |
| $(+1,-1)$ | $+J$ | $e^{-\beta J}$ |
| $(-1,+1)$ | $+J$ | $e^{-\beta J}$ |
| $(-1,-1)$ | $-J$ | $e^{\beta J}$ |

Both levels have multiplicity two. Adding the last column gives $Z=2e^{\beta J}+2e^{-\beta J}$. For the direct mean, multiply each energy by its weight and normalize:

$$
U=\frac{2(-J)e^{\beta J}+2(+J)e^{-\beta J}}{2e^{\beta J}+2e^{-\beta J}}=-J\tanh(\beta J).
$$

Independently, hold $J$ fixed and differentiate the log of the normalizer:

$$
-\frac{d}{d\beta}\log[4\cosh(\beta J)]=-\frac{4J\sinh(\beta J)}{4\cosh(\beta J)}=-J\tanh(\beta J).
$$

## Temperature checks

At high temperature $\beta J\to0$: all four probabilities tend to $1/4$, so the two signs of energy cancel. At low temperature $\beta J\to\infty$: the two aligned ground states each approach probability $1/2$, and the anti-aligned states disappear from the limiting distribution. This is a limit of positive temperatures, not substitution of $T=0$ into $1/(k_BT)$.

At every finite positive temperature $\cosh(\beta J)>0$. The finite exponential sum is real analytic and its logarithm is therefore locally real analytic. A smooth change in the frequencies of the two levels is not a phase transition. This argument does not decide what happens in a growing sequence of lattices.

## Depends on

- [Finite-graph Ising Hamiltonian](ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/hamiltonian.md)
- [Finite-graph Ising partition function](ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-z.md)
- [Mean energy in a finite canonical ensemble](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/mean-energy.md)
- [Helmholtz free energy](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/helmholtz-free-energy.md)

## Proof depends on

- [Finite-graph Ising Hamiltonian](ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/hamiltonian.md)
- [Finite-graph Gibbs weights](ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-weight.md)
- [Ising and canonical partition functions agree](ising-model-on-a-finite-graph/bridges-between-the-statmech-ising-model-and-phy/ising-z-eq-mathematical-partition-functi.md)
- [Log partition derivative equals minus mean energy](../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/deriv-log-partition-function.md)

## Sources

- David Tong, *Statistical Physics*, [§5.2, equations (5.192)–(5.193)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S5.html#SS2): Ising pair energy, ferromagnetic sign and configuration sum. The table specializes those equations to a graph with just one edge.
- Tong, [§1.3.1–1.3.2, equations (1.21)–(1.25)](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSS1): canonical weights and log differentiation; [§5.2.3, “Validity of Mean Field Theory”](https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S5.html#SS2.SSS3): finite sums and analyticity versus the thermodynamic limit.
