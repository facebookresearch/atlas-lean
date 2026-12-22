# Quantitative one-exchange emulation

Let $\delta:\mathbb N\to\mathbb N$ be the overhead and $\varepsilon:\mathbb N\to\mathbb R$ the
slack. Write $c_P(k)$ for the gate clock of a program $P$ at natural security parameter $k$.
Protocol $\pi$ emulates protocol $\phi$ within these bounds if for every intermediary $A$ and
every $t_A:\mathbb N\to\mathbb N$ with $c_A(k)+1\le t_A(k)$ for all $k$, there exists one
simulator $S$ satisfying both conditions:

- For every $k$, $c_S(k)+1\le\delta(t_A(k))$.
- For every environment $E$, every $k$, every natural $t_E\ge c_E(k)+1$ and every finite
  auxiliary bit string $z$, the total variation distance between the final-bit laws of $\pi$
  with $E,A$ and $\phi$ with $E,S$, both at $(k,z)$, is strictly less than $\varepsilon(t_E)$.

## Sources

- R. Canetti, [*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf), UC/EasyUC Summer School, Boston University (2025), slide 24, for simulator time and the strict total variation bound in terms of environment time. The gate clocks and the extra unit for each return lookup belong to this one-exchange model.
