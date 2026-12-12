# The program of a tiling system

For a [tiling system](recurring-solutions.md) $\mathcal T=(T,H_I,V_I,t_0)$, define the [normal program](../answer-sets-of-normal-programs.md) $P_{\mathcal T}$ with constant $c_0$, unary function $s$, unary predicates $\mathrm{Dom}$ and $\mathrm{Below}_{t_0}$, and a binary predicate $\mathrm{Tile}_t$ for each $t\in T$. The program consists of the fact $\mathrm{Dom}(c_0)$ and the following rules, with variables $X,Y$:

- Generate the domain: $\mathrm{Dom}(s(X))\leftarrow\mathrm{Dom}(X)$.
- For each $t\in T$, take a rule with head $\mathrm{Tile}_t(X,Y)$, positive body $\mathrm{Dom}(X),\mathrm{Dom}(Y)$, and negative body literals $\neg\mathrm{Tile}_{u}(X,Y)$ for every $u\in T\setminus\{t\}$.
- For each $(t,u)\in H_I$, take the constraint $\leftarrow\mathrm{Tile}_t(X,Y),\mathrm{Tile}_u(s(X),Y)$. For each $(t,u)\in V_I$, take $\leftarrow\mathrm{Tile}_t(X,Y),\mathrm{Tile}_u(X,s(Y))$.
- Use these three rules for recurrence in the first column:

$$
\begin{aligned}
\mathrm{Below}_{t_0}(Y)&\leftarrow\mathrm{Tile}_{t_0}(c_0,s(Y)),\\
\mathrm{Below}_{t_0}(Y)&\leftarrow\mathrm{Below}_{t_0}(s(Y)),\\
&\leftarrow\mathrm{Dom}(Y),\neg\mathrm{Below}_{t_0}(Y).
\end{aligned}
$$

## Depends on

- [Recurring solutions of a tiling system](recurring-solutions.md)
- [Normal programs, default negation and constraints](../answer-sets-of-normal-programs.md)

## Proof depends on

None; this is a definition.

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, [“Finite Groundings for ASP with Functions: A Journey through Consistency”](https://doi.org/10.24963/ijcai.2024/375), IJCAI 2024, §3.2, Definition 3, rules (3)–(9), p. 3388.
