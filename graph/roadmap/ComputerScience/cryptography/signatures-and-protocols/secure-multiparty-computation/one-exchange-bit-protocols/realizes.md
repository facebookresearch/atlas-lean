# One-exchange realization

A one-exchange protocol $\pi$ realizes a closed box $B$ from pairs of bits to pairs of bits when
$\pi$ qualitatively emulates the ideal protocol $I_B$. In $I_B$ the API input and reply are
relayed unchanged between the environment and $B$, and the backdoor input and reply pass
unchanged between the simulator and $B$.

## Sources

- R. Canetti, [*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf), UC/EasyUC Summer School, Boston University (2025), slides 26–27, for the ideal forwarding parties, the simulator's backdoor to the functionality and realization by emulation. Here there is one party and one exchange of bits.
