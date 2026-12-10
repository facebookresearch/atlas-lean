# Closeness of final-bit ensembles

Two families $X(k, z)$ and $Y(k, z)$ of probability
distributions on bits, indexed by the security parameter $k$ and the finite bit strings $z$, are
close when the function
$k \mapsto \sup_z |\Pr[X(k, z) = 1] - \Pr[Y(k, z) = 1]|$ is negligible. Only the final bits
are compared.

## Sources

- Derived here, as the bit-output case of the indistinguishability of executions in R. Canetti, [*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf), UC/EasyUC Summer School, Boston University (2025), slide 23.
