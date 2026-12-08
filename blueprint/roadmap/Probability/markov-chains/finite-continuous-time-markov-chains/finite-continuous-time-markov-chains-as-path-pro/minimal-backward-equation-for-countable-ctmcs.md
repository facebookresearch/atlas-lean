# Minimal backward equation for a countable CTMC

Let $Q=(q_{ij})$ be a stable conservative rate matrix on a nonempty countable set $I$ and $p_{ij}(t)=\mathbb P_i(X_t=j)$ the transition entries of its [minimal chain](jump-and-holding-time-construction-for-minimal-ctmcs.md), restricted to $I$. Write $q_i=-q_{ii}$. The entries are differentiable for $t>0$ with right derivatives at zero and satisfy

$$p'_{ij}(t)=\sum_{k\in I}q_{ik}p_{kj}(t),\qquad p_{ij}(0)=\delta_{ij}.$$

They are the minimal nonnegative solution: among all entrywise nonnegative families differentiable on $[0,\infty)$ (with a right derivative at zero) and satisfying the backward equation for every $t\ge0$ with $P(0)=I$, $p$ is least at every entry and time. No non-explosion assumption is needed.

## Depends on

- [Jump-and-holding-time construction of a minimal CTMC](jump-and-holding-time-construction-for-minimal-ctmcs.md)

## Proof

Condition on the first holding time and the next state. For $q_i>0$ the joint density of jumping to $k\ne i$ at time $s$ is $q_{ik}e^{-q_i s}$; after that jump the unused variables give the chain started at $k$. Thus

$$p_{ij}(t)=e^{-q_i t}\delta_{ij}+\int_0^t e^{-q_i s}\sum_{k\ne i}q_{ik}p_{kj}(t-s)\,ds.$$

The same formula holds at $q_i=0$, when every off-diagonal rate in that row is zero and the chain stays at $i$.

Each $p_{kj}$ is continuous on $[0,\infty)$. Starting at a state of positive rate, the first holding time has a continuous law and is independent of the jump sequence and subsequent holding variables. Therefore no finite jump time, or finite explosion time, has an atom at any deterministic time. Away from those times the sample path is locally constant, and bounded convergence applies to $\mathbf1_{\{X_t=j\}}$. At rate zero the path is constant. After substituting $u=t-s$ and multiplying by $e^{q_i t}$, the first-jump formula becomes

$$e^{q_i t}p_{ij}(t)=\delta_{ij}+\int_0^t e^{q_i u}\sum_{k\ne i}q_{ik}p_{kj}(u)\,du.$$

The sum is continuous by dominated convergence against the summable weights in row $i$. Differentiation gives the backward equation, with the right derivative at zero.

For minimality let $p^{(n)}_{ij}(t)=\mathbb P_i(X_t=j,\ t<J_n)$, with $p^{(0)}=0$. For $n\ge0$, first-jump conditioning gives the same integral formula for $p^{(n+1)}$, with $p^{(n)}$ inside the integral. Let $\widetilde p$ be any nonnegative solution. For a finite set $F\subset I\setminus\{i\}$, its backward equation gives

$$(e^{q_i t}\widetilde p_{ij}(t))'\ge e^{q_i t}\sum_{k\in F}q_{ik}\widetilde p_{kj}(t).$$

The right-hand side is continuous, so subtracting its integral and using monotonicity gives the corresponding lower bound on $e^{q_i t}\widetilde p_{ij}(t)$. Increase $F$ to $I\setminus\{i\}$ by monotone convergence. The resulting lower bound and the recurrence imply $\widetilde p\ge p^{(n)}$ for every $n$, by induction from $p^{(0)}=0$. Since $\{X_t=j,\ t<J_n\}$ increases to $\{X_t=j\}$ for $j\in I$, taking the limit proves minimality. This argument does not require locally bounded infinite rate sums for the competing solution.

## Sources

- C. Goldschmidt, [*SB3.1 Applied Probability*](https://courses.maths.ox.ac.uk/course/view.php?id=4409), Hilary Term 2021 notes, Theorem 4.15, pp. 18–19 (first-jump decomposition and minimality).
- J. R. Norris, [*Markov Chains*](https://www.statslab.cam.ac.uk/~jrn10//Markov/) (1997), §2.8 (backward equation).
