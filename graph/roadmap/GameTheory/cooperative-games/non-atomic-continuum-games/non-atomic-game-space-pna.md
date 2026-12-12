# Non-Atomic Games and the Space pNA

Let $(I,\mathcal{C})$ be a measurable space isomorphic to the unit interval with its Borel sets; the points of $I$ are the players and the members of $\mathcal{C}$ are the coalitions. A **game** is a function $v:\mathcal{C}\to\mathbb{R}$ with $v(\emptyset)=0$. A game is **monotonic** if $v(S)\le v(T)$ whenever $S\subseteq T$. The **variation norm** of a game is

$$
\lVert v\rVert=\sup\sum_{j=1}^k\bigl|v(S_j)-v(S_{j-1})\bigr|,
$$

the supremum being over all finite chains $\emptyset=S_0\subseteq S_1\subseteq\dots\subseteq S_k=I$ in $\mathcal{C}$, and $BV$ is the space of games of finite variation. Let $NA$ be the space of non-atomic countably additive finite signed measures on $(I,\mathcal{C})$, $NA^+$ its nonnegative members and $NA^1$ its probability measures, and let $FA$ be the space of bounded finitely additive games.

The space $pNA$ is the closed linear subspace of $BV$, in the variation norm, spanned by the powers $\mu^k$ of measures $\mu\in NA^+$ and $k=1,2,\dots$; equivalently, it is the closure of the set of polynomials in non-atomic measures.

An **automorphism** of $(I,\mathcal{C})$ is a bijection $\theta$ of $I$ such that $\theta$ and its inverse map $\mathcal{C}$ onto $\mathcal{C}$; it acts on games by $(\theta_*v)(S)=v\bigl(\theta(S)\bigr)$. A subspace $Q$ of $BV$ is **symmetric** if $\theta_*Q=Q$ for every automorphism $\theta$. A **value** on a symmetric subspace $Q$ is a map $\varphi:Q\to FA$ that is

- linear;

- symmetric, meaning $\varphi(\theta_*v)=\theta_*(\varphi v)$ for every automorphism $\theta$ and every $v\in Q$;

- positive, meaning that $\varphi v$ is monotonic whenever $v$ is; and

- efficient, meaning $(\varphi v)(I)=v(I)$.

## Sources

- Robert J. Aumann and Lloyd S. Shapley, *Values of Non-Atomic Games*, Princeton University Press, 1974 (reprint 2015), [doi:10.1515/9781400867080](https://doi.org/10.1515/9781400867080).
