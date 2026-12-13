# One-exchange ideal protocol

For a closed box $B$ from pairs of bits to pairs of bits, the ideal protocol $I_B$ applies an
identity table to the input pair, runs $B$ on that pair, then applies an identity table to the
output pair.

## Sources

- R. Canetti, [*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf), UC/EasyUC Summer School, Boston University (2025), slide 26, for forwarding between the parties and the ideal functionality. The pair of identity tables is the one-party, one-exchange construction used here.
