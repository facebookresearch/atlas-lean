# Random choice rule

A random choice rule records, for every menu of alternatives, the probability with which each available alternative is chosen; it is the basic object of stochastic choice theory and of random utility models.

**Setting.** $X$ is a nonempty set of alternatives and $\mathcal{A}$ is a collection of nonempty finite subsets of $X$, called menus (often all nonempty subsets of a finite $X$).

**Definition (Random choice rule).** A random choice rule is a map $\rho$ assigning to each $A\in\mathcal{A}$ a probability vector $\rho(\cdot,A)$ on $X$ supported on $A$:

$$
\rho(x,A)\ge 0\ \ (x\in A),\qquad \rho(x,A)=0\ \ (x\notin A),\qquad \sum_{x\in A}\rho(x,A)=1 .
$$

**Conventions.**

- For $B\subseteq X$ write $\rho(B,A)=\sum_{x\in A\cap B}\rho(x,A)$. For $x\ne y$ with $\{x,y\}\in\mathcal{A}$ the binary choice probabilities are $p(x,y)=\rho(x,\{x,y\})$, so $p(x,y)+p(y,x)=1$ on these pairs.
- $\rho$ is positive if $\rho(x,A)>0$ for all $A\in\mathcal{A}$ and $x\in A$, and regular if, for all $A,B\in\mathcal{A}$, $A\subseteq B$ implies $\rho(x,A)\ge\rho(x,B)$ for $x\in A$.
- $\rho$ is a random utility model if, for finite $X$, there is a probability $\mu$ on the strict linear orders $\succ$ of $X$ with $\rho(x,A)=\mu\{\succ:\ x\succ y\text{ for all }y\in A\setminus\{x\}\}$ for $x\in A$; an alternative that is not in $A$ has probability zero.
- A deterministic choice function is the case where every $\rho(\cdot,A)$ is a point mass.

## Depends on

None.

## Proof depends on

None.

## Sources

- Luce, R. D. (1959), Individual Choice Behavior: A Theoretical Analysis, Wiley. Related record of the preceding technical report: [A theory of individual choice behavior (1957)](https://doi.org/10.21236/ad0130718).
- [Revealed stochastic preference: a synthesis](https://doi.org/10.1007/s00199-004-0495-3) — McFadden, D. L. (2005), Economic Theory 26, 245–264.
- McFadden, D. and Richter, M. K. (1990), Stochastic rationality and revealed stochastic preference, in Chipman, McFadden and Richter (eds.), Preferences, Uncertainty, and Optimality, Westview Press. Related record: [Revealed stochastic preference: a synthesis (Studies in Economic Theory, pp. 1–20)](https://doi.org/10.1007/3-540-29578-x_1).
