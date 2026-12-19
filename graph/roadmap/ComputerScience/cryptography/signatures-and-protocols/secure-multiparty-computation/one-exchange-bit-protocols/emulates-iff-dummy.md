# Dummy sufficiency for one exchange

A one-exchange protocol $\pi$ emulates $\phi$ if and only if there is one intermediary $D$ such
that for every environment $E$, the final-bit law of $\pi$ with $E$ and the forwarding dummy is
close to that of $\phi$ with $E$ and $D$. For each $E$ the comparison is uniform over the common
auxiliary input as the security parameter grows; $D$ is chosen before $E$.

## Sources

- R. Canetti, [*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf), UC/EasyUC Summer School, Boston University (2025), slide 50, for the qualitative dummy-adversary criterion in static systems. The equivalence here is for one exchange of bits.
