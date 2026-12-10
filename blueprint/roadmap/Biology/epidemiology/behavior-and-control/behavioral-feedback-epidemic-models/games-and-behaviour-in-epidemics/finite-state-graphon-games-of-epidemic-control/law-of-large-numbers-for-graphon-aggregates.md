# Law of large numbers for graphon aggregates

This page concerns the stochastic model behind finite-state graphon games: a continuum of interacting jump processes whose rates depend on a graphon-weighted aggregate of the other players. It asks whether this random aggregate can be treated as a deterministic function of time, as the deterministic model of these games assumes.

**Setting.** A continuum of players indexed by $x\in I=[0,1]$ moves on a finite state space $E=\{1,\dots,n\}$ over a time horizon $[0,T]$. Heterogeneous interactions are given by a graphon $w:I\times I\to[0,1]$. Player $x$ in state $e$ chooses a control $a$ in a compact interval $A\subset\mathbb R$ and jumps to $e'$ at rate $q^x_{e,e'}(a,z)$, where $z$ is the current value of the player's aggregate. The rate matrix $Q^x(a,z)=[q^x_{e,e'}(a,z)]_{e,e'\in E}$ has nonnegative off-diagonal entries, and each of its rows sums to zero. The function $K:A\times E\to\mathbb R$ weights states and controls (e.g. infectious players' contact levels).

**Conditions.** The theorem uses the following conditions:

- (rates, Condition 2.3) $|q^x_{e,e'}(a,z)|\le q_{\max}$ for all $x,e,e',a,z$, for a finite constant $q_{\max}>0$. There is also a finite constant $C$ with $|q^x_{i,k+i}(a,z)-q^x_{j,k+j}(a,z')|\le C\big(\mathbf 1_{\{i\ne j\}}+|z-z'|^p\big)$ for $p=1,2$. In this bound, the indices of $E$ are taken cyclically, and $\mathbf 1_{\{i\ne j\}}$ equals $1$ if $i\ne j$ and $0$ otherwise.
- (impact, Condition 2.4) There are finite constants $L_K,C_K>0$ with $|K(a,e)-K(a',e)|\le L_K|a-a'|$ and $|K(a,e)|\le C_K$ for all $a,a'\in A$ and $e\in E$.

**Probabilistic model.** Let $(\Omega,\mathcal F,\mathbb P)$ be a probability space, and let $(I,\mathcal I,\lambda)$ be an extension of Lebesgue measure on $I$. A *Fubini extension* is a probability space $(\Omega\times I,\mathcal F\boxtimes\mathcal I,\mathbb P\boxtimes\lambda)$ that extends the product of these two spaces and on which Fubini's theorem holds. On such a space, the integrals of every integrable function, iterated in either order, exist and equal its double integral. The extension is *rich* if it carries a continuum of essentially pairwise independent random variables with any given laws. A family $(X^x)_{x\in I}$ is *essentially pairwise independent* if, for $\lambda$-almost every $x$, $X^x$ is independent of $X^y$ for $\lambda$-almost every $y$.

An *admissible control profile* is an $A$-valued, jointly measurable function $\alpha(x,t,e)$ on $I\times[0,T]\times E$ that is continuous in $t$ for every $(x,e)$. Under such a profile, player $x$ plays $\alpha^x_t=\alpha(x,t,X^x_{t-})$, where $X^x_{t-}$ is the player's state just before time $t$. The state process $X^x$ of player $x$ is an $E$-valued pure jump process with initial law $p^x_0$. It is driven by essentially pairwise independent Poisson random measures and jumps from $e$ to $e'$ at rate $q^x_{e,e'}(\alpha^x_t,Z^x_{t-})$. In this jump rate, the aggregate is the random quantity

$$Z^x_t=\int_Iw(x,y)\,K\big(\alpha^y_t,X^y_{t-}\big)\,dy.$$

*Almost surely* means for $\mathbb P\boxtimes\lambda$-almost every $(\omega,x)$. The deterministic forward equation for $p^x(t,e)=\mathbb P(X^x_t=e)$ is

$$\dot p^x(t,e)=\sum_{e'\in E}q^x_{e',e}\big(\alpha(x,t,e'),Z^x_t\big)p^x(t,e'),\qquad p^x(0,\cdot)=p^x_0,$$

with the deterministic aggregate $Z^x_t=\int_Iw(x,y)\sum_{e\in E}K\big(\alpha(y,t,e),e\big)\,p^y(t,e)\,dy$.

**Theorem.** Under Conditions 2.3 and 2.4, on a rich Fubini extension carrying essentially pairwise independent state processes $X^x$, for any admissible control profile the aggregate $Z^x$ is almost surely equal to a deterministic function, continuous in time for every $x$, so the deterministic forward equation for $p^x$ describes the random population exactly.

## Expansion

The forward equation is the Kolmogorov equation of each player's controlled chain.

## Sources

- Alexander Aurell, René Carmona, Gökçe Dayanıklı, Mathieu Laurière, "Finite State Graphon Games with Applications to Epidemics", Dynamic Games and Applications 12 (2022), 49–81, <https://doi.org/10.1007/s13235-021-00410-2>. Published version of arXiv:2106.07859, cited next; locators there refer to the arXiv version.
- Alexander Aurell, René Carmona, Gökçe Dayanıklı, Mathieu Laurière, "Finite State Graphon Games with Applications to Epidemics", arXiv:2106.07859 (2021): Proposition 4.4 and Theorem 4.5 (deterministic aggregate). <https://doi.org/10.48550/arXiv.2106.07859>
