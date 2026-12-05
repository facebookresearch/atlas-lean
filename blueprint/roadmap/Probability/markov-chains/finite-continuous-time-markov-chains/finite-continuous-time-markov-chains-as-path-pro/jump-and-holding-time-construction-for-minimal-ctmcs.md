# Jump-and-holding-time construction of a minimal CTMC

Let $I$ be a nonempty countable set with the discrete sigma-algebra and $Q=(q_{ij})$ a stable conservative rate matrix: $q_{ij}\ge0$ for $j\ne i$ and $q_i=-q_{ii}=\sum_{j\ne i}q_{ij}<\infty$ for each $i$. For any initial probability law $\lambda$ on $I$, take the discrete-time chain $(Y_n)_{n\ge0}$ with initial law $\lambda$ and transition probabilities

$$\pi_{ij}=q_{ij}/q_i\quad(j\ne i),\qquad \pi_{ii}=0\quad(q_i>0),$$

and $\pi_{ij}=\delta_{ij}$ when $q_i=0$. Given the chain, take independent holding times $S_{n+1}$ with law $\operatorname{Exp}(q_{Y_n})$, using $S_{n+1}=\infty$ at rate zero. Set $J_0=0$, $J_n=\sum_{k=1}^n S_k$ and $\zeta=\sup_n J_n$. With a new cemetery state $\partial$, set

$$X_t=Y_n\ \text{if }J_n\le t<J_{n+1},\qquad X_t=\partial\ \text{if }t\ge\zeta.$$

This defines a measurable, right-continuous, time-homogeneous Markov process, absorbed at $\partial$, with law determined by $Q$ and $\lambda$. Its restriction to $I$ has transition probabilities $p_{ij}(t)=\mathbb P_i(X_t=j)$ and

$$\sum_{j\in I}p_{ij}(t)=\mathbb P_i(t<\zeta).$$

Thus the row at $i$ has mass one for all $t\ge0$ exactly when the chain started at $i$ does not explode.

For the pure-birth examples, on $I=\{1,2,\ldots\}$ the pure-birth chain with rates $q_{n,n+1}=n^2$ explodes almost surely, while the one with rates $q_{n,n+1}=n$ does not, when started at $1$.

## Proof

Choose a fixed enumeration of $I$, use a sequence of independent uniform variables and cumulative row probabilities to sample $Y_0$ and each $Y_{n+1}$, and use a separate independent sequence $U_{n+1}$ uniform on $(0,1)$ to set $S_{n+1}=-\log U_{n+1}/q_{Y_n}$ at positive rates and $\infty$ otherwise. This fixes the joint law of all coordinates. For each $j\in I$, the event $X_t=j$ is the countable union of the measurable conditions $Y_n=j$, $J_n\le t<J_{n+1}$, also jointly in $(t,\omega)$; the cemetery event is $t\ge\zeta$. Every finite holding time is positive almost surely. This gives a unique interval for $t<\zeta$, right continuity at each finite time, and a constant path once a rate-zero state or the cemetery is reached. No left limit at a finite explosion time is asserted.

For deterministic $t$, on $J_n\le t<J_{n+1}$, the past path is determined by the visited states and completed holding times up to $J_n$ and by survival of the current clock to age $t-J_n$. Conditional on these data, the residual holding time at a positive rate is again exponential at that rate by memorylessness. The next state has law $\pi_{Y_n,\cdot}$, independent of the residual holding time, and subsequent steps use fresh independent variables. Thus the conditional future on each such event has the construction law starting at $X_t$; on $\zeta\le t$ it is constant. This proves the Markov property. Summing the disjoint events $X_t=j$ gives the row-sum identity, and the non-explosion equivalence follows by taking $t$ through positive integers.

For the pure-birth examples the holding times are independent exponentials with rates $a_n=q_{n,n+1}$. If $\sum_n1/a_n<\infty$, monotone convergence gives a finite expectation for $\zeta$, hence finite explosion time almost surely. Otherwise, with $e^{-\infty}=0$,

$$\mathbb E_1[e^{-\zeta}]=\lim_{N\to\infty}\prod_{n=1}^N(1+1/a_n)^{-1}=0.$$

The last limit follows from $\log(1+x)\ge\tfrac12\min(x,1)$ for $x\ge0$, so $\zeta=\infty$ almost surely. Apply the criterion to $a_n=n^2$ and $a_n=n$.

## Informally uses

- [Path of a continuous-time Markov chain](ctmc-path.md), the corresponding finite construction.
- [Rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md), the finite-state version of the rate assumptions.

## Sources

- P. S. Dey, [*Applied Stochastic Processes*, Lecture 20: Explosion time and Minimal Chain](https://psdey.web.illinois.edu/MATH466SP24/lec20.pdf) (2024), Example 20.2 (pure-birth explosion) and Theorem 20.10 (minimal chain).
- C. Goldschmidt, [*SB3.1 Applied Probability*](https://courses.maths.ox.ac.uk/course/view.php?id=4409), Hilary Term 2021 notes, Theorem 3.7 (pure-birth criterion), Definition 4.2 (construction) and Proposition 4.8 (Markov property).
- J. R. Norris, [*Markov Chains*](https://www.statslab.cam.ac.uk/~jrn10//Markov/) (1997), §§2.2–2.7 (jump chains, holding times and explosion).
