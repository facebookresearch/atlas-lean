# One-exchange execution law

At natural security parameter $k$ and finite auxiliary bit string $z$, sample an input bit $x$,
a command bit $m$ and an observation table $o$ from the environment $E$ on $z$. Run the
intermediary $A$ on $m$ to obtain a backdoor bit $u$ and a return table $r$. Run the protocol
$\pi$ on $(x,u)$ to obtain a reply bit $y$ and a backdoor reply bit $v$. Both $A$ and $\pi$
run at $k$ with empty auxiliary string. The execution law is the distribution of $o(y,r(v))$.

## Sources

- R. Canetti, [*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf), UC/EasyUC Summer School, Boston University (2025), slides 17 and 20–21. The tutorial gives the binary output and the environment, adversary and protocol interfaces; the fixed exchange of bits and its two return tables are defined here.
