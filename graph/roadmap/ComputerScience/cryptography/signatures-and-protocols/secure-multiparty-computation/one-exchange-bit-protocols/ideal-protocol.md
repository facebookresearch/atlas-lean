# One-exchange ideal protocol

For a box $B$, a closed program from pairs of bits to pairs
of bits, the ideal protocol $I_B$ passes the input pair to $B$ through an identity table and the
output pair of $B$ back through another: the main party relays the input bit and the reply bit
between the environment and $B$, and the backdoor bits pass directly between the intermediary and
$B$. The two relays cost two table lookups, counted in the protocol.

## Sources

- Derived here, as the one-party case of the ideal protocol of R. Canetti, [*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf), UC/EasyUC Summer School, Boston University (2025), slides 25–26.
