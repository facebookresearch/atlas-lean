# Quantitative one-exchange emulation

Let $\delta : \mathbb N \to \mathbb N$ and
$\varepsilon : \mathbb N \to \mathbb R$. A protocol $\pi$ emulates $\phi$ with overhead $\delta$
and slack $\varepsilon$ when for every intermediary $A$ and every $t_A : \mathbb N \to \mathbb N$
with $c_A(k) + 1 \le t_A(k)$ for all $k$, where $c_A$ is the gate clock of $A$ and the $1$
counts its return lookup, there is an intermediary $S$ with $c_S(k) + 1 \le \delta(t_A(k))$ for
all $k$, such that for every environment $E$, parameter $k$, bound $t_E \ge c_E(k) + 1$ and
auxiliary string $z$, the total variation distance between the execution laws of $\pi$ with $E$
and $A$ and of $\phi$ with $E$ and $S$ at $k$ and $z$ is less than $\varepsilon(t_E)$. Neither
$\delta$ nor $\varepsilon$ need be monotone.

## Sources

- Derived here, as the one-exchange case of the quantitative formulation in R. Canetti, [*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf), UC/EasyUC Summer School, Boston University (2025), slide 24.
