# Qualitative one-exchange emulation

A one-exchange protocol $\pi$ emulates a one-exchange protocol $\phi$ if for each intermediary
$A$ there is one simulator $S$ such that the following holds for every environment $E$: the
final-bit law of $\pi$ with $E,A$ is close to that of $\phi$ with $E,S$. For each $E$, closeness
bounds the absolute difference in probabilities of $1$ by a negligible function of the security
parameter, uniformly over the common auxiliary input.

## Sources

- R. Canetti, [*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf), UC/EasyUC Summer School, Boston University (2025), slides 22–23, for the order of the simulator and environment quantifiers in polynomial-time static-system emulation. Here they range over finite-register programs for one exchange of bits.
