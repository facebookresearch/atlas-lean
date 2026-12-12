# Infinite and supermodular strategic games

This page fixes the vocabulary used by the existence theorems for strategic games with infinite strategy sets: compact continuous games, quasiconcavity in a player's own strategy, mixed extensions over compact spaces, and the lattice-theoretic notions behind games with strategic complementarities.

## Definitions

**Strategic game.** A strategic game is a triple $G=(N,(S_i)_{i\in N},(u_i)_{i\in N})$, where $N=\lbrace 1,\dots,n\rbrace$ is a finite set of players, each $S_i$ is a nonempty set of strategies, and each $u_i\colon S\to\mathbb{R}$ is a payoff function on the set of strategy profiles $S=\prod_{i\in N}S_i$. For $s\in S$ write $s=(s_i,s_{-i})$ with $s_{-i}\in S_{-i}=\prod_{j\ne i}S_j$.

**Pure Nash equilibrium.** A profile $s^{\ast}\in S$ is a pure Nash equilibrium of $G$ if

$$
u_i(s^{\ast})\ge u_i(s_i,s^{\ast}_{-i})\quad\text{for every } i\in N \text{ and every } s_i\in S_i .
$$

**Best-reply correspondence.** The best-reply correspondence of player $i$ is $B_i(s_{-i})=\operatorname{argmax}_{s_i\in S_i}u_i(s_i,s_{-i})$, and $s^{\ast}$ is a pure Nash equilibrium exactly when $s^{\ast}_i\in B_i(s^{\ast}_{-i})$ for every $i$.

**Compact and continuous games.** The game $G$ is compact if every $S_i$ is a nonempty compact subset of a Hausdorff topological space and every $u_i$ is bounded; it is continuous if every $u_i$ is continuous on $S$ with the product topology.

**Quasiconcavity in own strategy.** When each $S_i$ is a convex subset of a real vector space, $u_i$ is quasiconcave in $s_i$ if for every $s_{-i}\in S_{-i}$ and every $\alpha\in\mathbb{R}$ the upper level set $\lbrace s_i\in S_i : u_i(s_i,s_{-i})\ge\alpha\rbrace$ is convex.

**Mixed extension.** Let each $S_i$ be a compact Hausdorff space and each $u_i$ be bounded and Borel measurable. Let $\Delta(S_i)$ be the set of regular Borel probability measures on $S_i$ with the weak-$\ast$ topology. The mixed extension of $G$ is the game with strategy sets $\Delta(S_i)$ and payoffs

$$
U_i(\sigma_1,\dots,\sigma_n)=\int_S u_i\mathrm{d}(\sigma_1\otimes\cdots\otimes\sigma_n).
$$

Here $\sigma_1\otimes\cdots\otimes\sigma_n$ denotes the unique regular Borel probability measure on $S$ that extends the product measure, that is, assigns $\sigma_1(B_1)\cdots\sigma_n(B_n)$ to every rectangle $B_1\times\cdots\times B_n$ of Borel sets $B_i\subseteq S_i$.

A mixed strategy Nash equilibrium of $G$ is a pure Nash equilibrium of its mixed extension.

**Lattices.** A partially ordered set $(L,\le)$ is a lattice if every two elements $x,y$ have a least upper bound $x\vee y$ and a greatest lower bound $x\wedge y$; it is a complete lattice if every nonempty subset has a supremum and an infimum in $L$. A product of lattices is ordered coordinatewise.

**Order semicontinuity.** A function $f\colon L\to\mathbb{R}\cup\lbrace -\infty\rbrace$ on a complete lattice is order upper semicontinuous if, along every chain $C\subseteq L$, the limit superior of $f(x)$ as $x$ increases in $C$ to $\sup C$ is at most $f(\sup C)$, and the limit superior of $f(x)$ as $x$ decreases in $C$ to $\inf C$ is at most $f(\inf C)$. A real-valued function $f\colon L\to\mathbb{R}$ is order continuous if both $f$ and $-f$ are order upper semicontinuous; order continuity is used only for real-valued functions, so that $-f$ never takes the value $+\infty$.

**Supermodularity and increasing differences.** A function $f$ on a lattice is supermodular if $f(x\vee y)+f(x\wedge y)\ge f(x)+f(y)$ for all $x,y$. A payoff $u_i$ has increasing differences in $(s_i,s_{-i})$ if for all $s_i'\ge s_i$ and $s_{-i}'\ge s_{-i}$

$$
u_i(s_i',s_{-i}')-u_i(s_i,s_{-i}')\ge u_i(s_i',s_{-i})-u_i(s_i,s_{-i}).
$$

**Supermodular game.** Following Milgrom and Roberts, $G$ is a supermodular game if every $S_i$ is a complete lattice and every $u_i\colon S\to\mathbb{R}$ is bounded above, order upper semicontinuous in $s_i$ for each fixed $s_{-i}$, order continuous in $s_{-i}$ for each fixed $s_i$, supermodular in $s_i$ for each fixed $s_{-i}$, and has increasing differences in $(s_i,s_{-i})$. Milgrom and Roberts also allow the value $-\infty$, which encodes restrictions on a player's own strategies; this page uses real-valued payoffs, for which order continuity is defined above.

## Depends on

- [Existence of mixed Nash equilibria in finite games](../../noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md)

## Sources

- I. L. Glicksberg, "A Further Generalization of the Kakutani Fixed Point Theorem, with Application to Nash Equilibrium Points", *Proceedings of the American Mathematical Society* 3(1):170–174, 1952, [doi:10.1090/s0002-9939-1952-0046638-5](https://doi.org/10.1090/s0002-9939-1952-0046638-5).
- Paul Milgrom and John Roberts, "Rationalizability, Learning, and Equilibrium in Games with Strategic Complementarities", *Econometrica* 58(6):1255–1277, 1990, [doi:10.2307/2938316](https://doi.org/10.2307/2938316).
