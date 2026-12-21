# Ternary extension of a Boolean function

Let $B=\{0,1\}$ and $T=\{0,1,\mathsf{u}\}$, where $\mathsf{u}$ stands for an unknown bit. For a Boolean function $f:B^k\to B$ of finite arity $k$ and a vector $x\in T^k$, form the set of **resolutions**

$$
R(x)=\{y\in B^k : y_i=x_i\text{ whenever }x_i\in B\}.
$$

Each unknown coordinate can be filled independently. For $k=0$, this page's own convention, not the source's, takes $B^0$ and $T^0$ to be the singleton of the empty tuple, so that $\widetilde f$ is the constant $f$.

The **ternary extension** (or **hazard-free extension**) $\widetilde f:T^k\to T$ returns a bit when the resolutions agree on the output, and reports uncertainty when they disagree:

$$
\widetilde f(x)=
\begin{cases}
b & \text{if } \{f(y):y\in R(x)\}=\{b\},\quad b\in B,\\
\mathsf{u} & \text{if } \{f(y):y\in R(x)\}=\{0,1\}.
\end{cases}
$$

For the individual gates, using $0<\mathsf{u}<1$ to tabulate their values, disjunction takes the maximum, conjunction the minimum, and negation interchanges the two bits while fixing $\mathsf{u}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Ikenmeyer, B. Komarath and N. Saurabh, [*Karchmer-Wigderson Games for Hazard-Free Computation*](https://doi.org/10.4230/LIPIcs.ITCS.2023.74), ITCS 2023, §1, p. 74:2, gate conventions preceding equation (1), equation (1) and footnote 2: the three basic gates, resolutions, the output rule and the two names.
- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), §2.3.3.1, pp. 33–34, Figure 2.17: circuit notation $\Phi$ for the unknown and the gate tables. The definition above follows the ITCS paper.
