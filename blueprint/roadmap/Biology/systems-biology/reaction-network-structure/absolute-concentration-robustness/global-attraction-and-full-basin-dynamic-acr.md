# Global attraction and full basin dynamic ACR

This page relates two properties of a smooth dynamical system on the nonnegative orthant. The first is global attraction to a positive steady state. The second is dynamic absolute concentration robustness (ACR) in every variable, including the full basin type.

**Setting.** Let $\dot x=f(x)$ be a smooth dynamical system on $\mathbb{R}^n_{\ge0}$, with the orthant forward invariant; mass-action reaction networks are the main example. The *variables* are the coordinates $x_1,\dots,x_n$, and $f_i$ is the $i$-th component of $f$. A *positive steady state* is a point $x\in\mathbb{R}^n_{>0}$ with $f(x)=0$. It is *globally attracting* if its basin of attraction is the positive orthant $\mathbb{R}^n_{>0}$. The *kinetic subspace* is $\mathrm{span}(\mathrm{Im}\,f)$. Two points $x,y$ are *compatible* if $y-x$ lies in this subspace, and two sets are compatible if some pair of their points is.

**Definitions.**

- **Dynamic ACR.** For some $i$ with $f_i\not\equiv0$ and some $a_i^*>0$, every positive initial condition compatible with $\{x\in\mathbb{R}^n_{>0}:x_i=a_i^*\}$ has a unique solution on a maximal interval $[0,T_0)$, with $T_0\in(0,\infty]$ depending on the initial condition, and $x_i(t)\to a_i^*$ as $t\to T_0$. Any such $x_i$ is a *dynamic ACR variable*, and $a_i^*$ is its *dynamic ACR value*.
- **Full basin.** Let $N_{i,a_i^*}$ be the set of $i$-th coordinates of positive points that are *not* compatible with $\{x_i=a_i^*\}$. A dynamic ACR variable is *full basin* if $N_{i,a_i^*}=\varnothing$.

**Theorem.** A globally attracting positive steady state makes every variable a full basin dynamic ACR variable. Conversely, if every variable is dynamic ACR, the system has a globally attracting positive steady state, so every variable is full basin dynamic ACR.

## Expansion

For the converse, let $a_j^*$ be the dynamic ACR value of $x_j$. Since $f_i\not\equiv0$ for every $i$, the kinetic subspace is transversal to each hyperplane. So there is a neighborhood of $a^*=(a_1^*,\dots,a_n^*)$ compatible with all of them, and trajectories starting there converge to $a^*$. If the kinetic subspace were a proper subspace, some invariant compatibility class would meet this neighborhood without containing $a^*$, a contradiction. Hence the kinetic subspace is $\mathbb{R}^n$ and $a^*$ attracts globally.

## Sources

- Badal Joshi and Gheorghe Craciun, "Foundations of static and dynamic absolute concentration robustness", Journal of Mathematical Biology 85 (2022), 53, <https://doi.org/10.1007/s00285-022-01823-2>; numbering as in arXiv:2104.14070: Theorem 2.6, parts 2 and 3.
