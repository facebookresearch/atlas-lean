# One-exchange execution law

Take a protocol $\pi$, a closed program from pairs of bits to
pairs of bits; an environment $E$, an open program that chooses its first activation; and an
intermediary $A$, a closed program that maps a bit to a bit and a table on bits. At security
parameter $k$ and auxiliary string $z$: $E$ gives an input bit $x$, a command bit $m$ and an
output table $o$; $A$ maps $m$ to a backdoor bit $u$ and a return table $r$; $\pi$ maps $(x, u)$
to a reply bit $y$ and a backdoor reply bit $v$; and the final bit is $o(y, r(v))$. Only $E$ reads
$z$, the three programs use independent randomness, and no message carries an address or a
sender. The execution law is the probability distribution of the final bit.

## Sources

- Derived here, as the one-exchange case of the protocol execution of R. Canetti, [*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf), UC/EasyUC Summer School, Boston University (2025), slides 17 and 20–21.
