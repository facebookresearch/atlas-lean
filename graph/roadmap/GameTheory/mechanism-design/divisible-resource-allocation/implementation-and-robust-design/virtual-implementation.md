# Virtual implementation

Virtual implementation relaxes exact implementation: a social choice function is virtually implementable if, for every tolerance, some mechanism exactly implements a lottery-valued rule lying within that tolerance of it at every state, so a deterministic target outcome is reached with probability arbitrarily close to one.

**Setting.** There are $n\ge 2$ agents, a finite outcome set $A$ and the set $\Delta(A)$ of lotteries on $A$. States form a set $\Theta$ (under incomplete information, $\Theta$ is the set of type profiles). At each state agent $i$ evaluates lotteries by expected utility with a von Neumann-Morgenstern utility $u_i(\cdot,\theta):A\to\mathbb{R}$. Lotteries are compared by

$$
d(p,p')=\max_{a\in A}\lvert p(a)-p'(a)\rvert .
$$

A social choice function is a map $f:\Theta\to\Delta(A)$; deterministic rules are identified with degenerate lotteries. A mechanism is a pair $(M,g)$ with $M=M_1\times\dots\times M_n$ and $g:M\to\Delta(A)$, and a solution concept $S$ (Nash equilibrium, Bayesian equilibrium, iterated deletion of dominated strategies, and so on) selects at each state a set of message profiles.

**Definition (Virtual implementation).** The rule $f$ is virtually $S$-implementable if for every $\varepsilon>0$ there are a social choice function $f_\varepsilon:\Theta\to\Delta(A)$ and a mechanism $(M,g)$ such that

$$
\sup_{\theta\in\Theta}d\bigl(f(\theta),f_\varepsilon(\theta)\bigr)\le\varepsilon
$$

and $(M,g)$ exactly $S$-implements $f_\varepsilon$: at every state the $S$-solution set is nonempty and every $S$-solution induces the lottery $f_\varepsilon(\theta)$.

**Conventions.**

- The tolerance is uniform over states; exact implementation is the case $\varepsilon=0$.
- Because $A$ is finite, any norm on $\mathbb{R}^A$ gives the same notion.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Abreu and Sen, Virtual Implementation in Nash Equilibrium, Econometrica 59 (1991)](https://doi.org/10.2307/2938171)
