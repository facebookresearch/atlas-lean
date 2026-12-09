# Existence of solutions to graphon-game FBODEs

This page concerns finite-state graphon games, in which a continuum of players with graphon-weighted interactions controls its jump rates, as in epidemic models with contact control. It asks when the continuum of coupled forward–backward ODEs (FBODEs) that characterizes their equilibria has a solution.

**Setting.** A continuum of players indexed by $x\in I=[0,1]$ moves on a finite state space $E=\{1,\dots,n\}$ (for example $E=\{S,I,R\}$) over a time horizon $[0,T]$. Heterogeneous interactions are given by a graphon $w:I\times I\to[0,1]$. Player $x$ in state $e$ chooses a control $a$ (for instance a contact factor) in the control set $A$, which is a compact interval of $\mathbb R$. The player then jumps to $e'$ at rate $q^x_{e,e'}(a,Z^x_t)$. The rate matrix $Q^x(a,z)=[q^x_{e,e'}(a,z)]_{e,e'\in E}$ has nonnegative off-diagonal entries, and each of its rows sums to zero. The *neighbourhood aggregate* is

$$Z^x_t=\int_Iw(x,y)\sum_{e\in E}K\big(\phi^y(t,e),e\big)\,p^y(t,e)\,dy,$$

where $\phi^y(t,e)$ is the control that player $y$ uses in state $e$ at time $t$. The quantity $p^y(t,e)$ is the probability that player $y$ is in state $e$ at time $t$, and $p^y_0$ is the initial distribution of player $y$. The function $K:A\times E\to\mathbb R$ weights states and controls (e.g. infectious players' contact levels).

Each player minimizes an expected running cost $f^x(t,e,z,a)$ plus a terminal cost $g^x(e,Z^x_T)$, given the aggregate flow.

The Hamiltonian of player $x$ is $H^x(t,e,z,h,a)=\mathbf 1_eQ^x(a,z)h+f^x(t,e,z,a)$ for $h\in\mathbb R^E$, where $\mathbf 1_e$ is the coordinate row vector of $e$. For every $(t,e,z,h)$, the map $a\mapsto H^x(t,e,z,h,a)$ has a unique minimizer $\hat a^x_e(t,z,h)$ over $A$, called the *Hamiltonian minimizer*. The minimized Hamiltonian is $\hat H^x(t,e,z,h)=H^x\big(t,e,z,h,\hat a^x_e(t,z,h)\big)$.

For a function $u:E\to\mathbb R$ and a state $e\in E$, $\Delta_eu$ is the vector in $\mathbb R^E$ with entries $\Delta_eu(e')=u(e')-u(e)$. For a function $u^x$ on $[0,T]\times E$, the expression $u^x(t,\cdot)$ denotes the vector $(u^x(t,e'))_{e'\in E}$, and dots denote time derivatives. The feedback is $\hat\phi^x(t,e)=\hat a^x_e(t,Z^x_t,u^x(t,\cdot))$.

**Conditions.** The theorem uses the following conditions:

- (rates, Condition 2.3) $|q^x_{e,e'}(a,z)|\le q_{\max}$ for all $x,e,e',a,z$, for a finite constant $q_{\max}>0$. There is also a finite constant $C$ with $|q^x_{i,k+i}(a,z)-q^x_{j,k+j}(a,z')|\le C\big(\mathbf 1_{\{i\ne j\}}+|z-z'|^p\big)$ for $p=1,2$ and all $x,a,i,j,k,z,z'$. In this bound, the indices of $E$ are taken cyclically, and $\mathbf 1_{\{i\ne j\}}$ equals $1$ if $i\ne j$ and $0$ otherwise.
- (impact, Condition 2.4) There are finite constants $L_K,C_K>0$ with $|K(a,e)-K(a',e)|\le L_K|a-a'|$ and $|K(a,e)|\le C_K$ for all $a,a'\in A$ and $e\in E$.
- (control-affine rates and convex costs, Condition 2.7) The rate matrix is $Q^x(a,z)=Q_1(z)+aQ_2(z)$, where $Q_1$ and $Q_2$ are matrix-valued functions of $z$ and $Q_2$ is locally Lipschitz. The map $a\mapsto f^x(t,e,z,a)$ is $C^1$ and strongly convex uniformly in $(t,e,z)$, with a constant $\lambda>0$. The map $(t,z)\mapsto\partial_af^x$ is locally Lipschitz uniformly in $(a,e)$. The functions $f$ and $g$ are uniformly bounded, and $z\mapsto f^x(t,e,z,a)$ is continuous.

These conditions make the Hamiltonian minimizer $\hat a$ locally Lipschitz. For $c>0$, $L_{\hat a}(c)$ denotes a Lipschitz constant of $[-c,c]\ni z\mapsto\hat a^x_e(t,z,h)$. The norm of the graphon is $\|w\|_{L^2(I\times I)}=\big(\int_I\int_Iw(x,y)^2\,dx\,dy\big)^{1/2}$.

**Forward–backward system.** Let (FB) denote the following continuum, over $x\in I$, of coupled forward–backward ODEs:

$$\begin{aligned} \dot p^x(t,e)&=\sum_{e'}q^x_{e',e}\big(\hat\phi^x(t,e'),Z^x_t\big)p^x(t,e'),&p^x(0,\cdot)&=p^x_0,\\ \dot u^x(t,e)&=-\hat H^x\big(t,e,Z^x_t,\Delta_eu^x(t,\cdot)\big),&u^x(T,\cdot)&=g^x(\cdot,Z^x_T). \end{aligned}$$

The aggregate formula above, with $\phi^y=\hat\phi^y$, closes (FB). The space $C([0,T];L^2(I\times E)^2)$ consists of continuous maps from $[0,T]$ into pairs of square-integrable functions on $I\times E$. A solution is bounded when it is bounded in uniform norm. A probability vector has nonnegative entries that sum to one.

**Theorem.** Assume Conditions 2.3, 2.4 and 2.7. If $\|w\|_{L^2(I\times I)}\,L_K\,L_{\hat a}(C_K)<1$, where $L_K$ and $L_{\hat a}(C_K)$ are Lipschitz constants of $K$ and of the minimizer on the relevant bounded set, then the continuum of coupled forward–backward ODEs (FB), closed by the aggregate formula above, has a bounded solution $(u,p)\in C([0,T];L^2(I\times E)^2)$ with each $p^x(t,\cdot)$ a probability vector.

## Expansion

The forward equation is the Kolmogorov equation of each player's controlled chain; the backward equation is its dynamic-programming equation. Existence is a Banach fixed point on the aggregate: given $Z$, solve the decoupled HJB and Kolmogorov equations, then recompute $Z$. The smallness condition makes this map a contraction in $L^2$, because the graphon enters only through the integral operator with kernel $w$.

## Sources

- Alexander Aurell, René Carmona, Gökçe Dayanıklı, Mathieu Laurière, "Finite State Graphon Games with Applications to Epidemics", Dynamic Games and Applications 12 (2022), 49–81, <https://doi.org/10.1007/s13235-021-00410-2>. Published version of arXiv:2106.07859, cited next; locators there refer to the arXiv version.
- Alexander Aurell, René Carmona, Gökçe Dayanıklı, Mathieu Laurière, "Finite State Graphon Games with Applications to Epidemics", arXiv:2106.07859 (2021): Theorem 2.8 (existence for the forward–backward system). <https://doi.org/10.48550/arXiv.2106.07859>
