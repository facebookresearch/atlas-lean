# HJB verification for finite-state graphon games

This page concerns one player's optimal control problem in a finite-state graphon game when the aggregate flow that the player faces is given. It asks when a solution of the Hamilton–Jacobi–Bellman (HJB) system is that player's value function, and how to obtain an optimal feedback control from it.

**Setting.** A continuum of players indexed by $x\in I=[0,1]$ moves on a finite state space $E$ (for example $E=\{S,I,R\}$) over a time horizon $[0,T]$. Heterogeneous interactions are given by a graphon $w:I\times I\to[0,1]$. Player $x$ in state $e$ chooses a control $a$ in a control set $A$ (for instance a contact factor) and jumps to $e'$ at rate $q^x_{e,e'}(a,Z^x_t)$. The rate matrix $Q^x(a,z)=[q^x_{e,e'}(a,z)]_{e,e'\in E}$ has nonnegative off-diagonal entries, and each of its rows sums to zero. Here $Z^x_t$ is the *neighbourhood aggregate*

$$Z^x_t=\int_Iw(x,y)\sum_{e\in E}K\big(\phi^y(t,e),e\big)\,p^y(t,e)\,dy,$$

where $\phi^y(t,e)$ is the control that player $y$ uses in state $e$ at time $t$, $p^y(t,\cdot)$ is the state distribution of player $y$, and $K$ weights states and controls (e.g. infectious players' contact levels). Throughout this page, the flow $t\mapsto Z^x_t$ is given.

Player $x$ uses a control $\sigma=(\sigma_t)_{t\in[0,T]}$ and has state process $X^x$. The player pays the expected running cost $f^x$ plus the terminal cost $g^x(e,Z^x_T)$:

$$J^x(\sigma;Z^x)=\mathbb E\Big[\int_0^Tf^x(t,X^x_t,Z^x_t,\sigma_t)\,dt+g^x(X^x_T,Z^x_T)\Big].$$

The value function of player $x$ for the given flow assigns to each $(t,e)\in[0,T]\times E$ the smallest such expected cost, taken over controls, for the player started in state $e$ at time $t$. In that case, the running cost is integrated over $[t,T]$. A Markov control is a feedback $\phi(t,e)$ that depends on time and on the player's own state.

The Hamiltonian of player $x$ is $H^x(t,e,z,h,a)=\mathbf 1_eQ^x(a,z)h+f^x(t,e,z,a)$ for $h\in\mathbb R^E$, where $\mathbf 1_e$ is the coordinate row vector of $e$. For every $(t,e,z,h)$, the map $a\mapsto H^x(t,e,z,h,a)$ is assumed to have a unique measurable minimizer $\hat a^x_e(t,z,h)$ over $A$, called the *Hamiltonian minimizer*. The minimized Hamiltonian is $\hat H^x(t,e,z,h)=H^x\big(t,e,z,h,\hat a^x_e(t,z,h)\big)$.

For a function $u:E\to\mathbb R$ and a state $e\in E$, $\Delta_eu$ is the vector in $\mathbb R^E$ with entries $\Delta_eu(e')=u(e')-u(e)$ for $e'\in E$. Because the rows of $Q^x$ sum to zero, $\mathbf 1_eQ^x(a,z)h=\mathbf 1_eQ^x(a,z)\Delta_eh$. For a function $u^x$ on $[0,T]\times E$, the expression $u^x(t,\cdot)$ denotes the vector $(u^x(t,e'))_{e'\in E}$, and $\dot u^x(t,e)$ denotes the time derivative of $u^x(t,e)$. A $C^1$ solution is one that is continuously differentiable in $t$.

**Theorem.** If $u^x(t,e)$ is a $C^1$ solution of the HJB system $\dot u^x(t,e)=-\hat H^x\big(t,e,Z^x_t,\Delta_eu^x(t,\cdot)\big)$, $u^x(T,e)=g^x(e,Z^x_T)$, with $\Delta_eu(e')=u(e')-u(e)$ and $\hat H$ the minimized Hamiltonian, then $u^x$ is the value function for the given flow, and the Hamiltonian minimizer $\hat\phi^x(t,e)=\hat a^x_e(t,Z^x_t,u^x(t,\cdot))$ is an optimal Markov control.

## Expansion

The HJB system is the dynamic-programming equation of each player's controlled chain when the aggregate flow is given.

## Sources

- Alexander Aurell, René Carmona, Gökçe Dayanıklı, Mathieu Laurière, "Finite State Graphon Games with Applications to Epidemics", Dynamic Games and Applications 12 (2022), 49–81, <https://doi.org/10.1007/s13235-021-00410-2>. Published version of arXiv:2106.07859, cited next; locators there refer to the arXiv version.
- Alexander Aurell, René Carmona, Gökçe Dayanıklı, Mathieu Laurière, "Finite State Graphon Games with Applications to Epidemics", arXiv:2106.07859 (2021): Theorem 2.6 (verification). <https://doi.org/10.48550/arXiv.2106.07859>
