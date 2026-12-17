# Sigma rule for strategy selection under weak selection

Consider two strategies $A$ and $B$ with payoff matrix

$$\begin{array}{c|cc} & A & B \\ \hline A & R & S \\ B & T & P \end{array}$$

($R$: payoff of $A$ against $A$; $S$: $A$ against $B$; $T$: $B$ against $A$; $P$: $B$ against $B$). Consider a finite population with a fixed structure and a finite state space, payoffs linear in $R, S, T, P$ with no constant term, fitness $1 + w\cdot\text{payoff}$, mutation between strategies, and an update rule; say that $A$ is *favoured* if it is more abundant than $B$ in the mutation–selection equilibrium, and *disfavoured* if it is less abundant. Suppose that the update rule is such that (i) the transition probabilities are infinitely differentiable at $w = 0$, (ii) the rule is symmetric in the two strategies, and (iii) in the game $R = T = P = 0$, $S = 1$, strategy $A$ is not disfavoured to first order in $w$. The page assumes that, in the limit of weak selection and to first order in $w$, $A$ is favoured in the game $R = 1$, $S = T = P = 0$ or in the game $R = T = P = 0$, $S = 1$. Then, in the limit of weak selection $w \to 0$, to first order in $w$, there is a constant $\sigma \in \mathbb{R} \cup \{\infty\}$ depending on the population structure, the update rule and the mutation rate, but not on $R, S, T, P$, such that $A$ is favoured if and only if

$$\sigma R + S \ >\ T + \sigma P ;$$

for $\sigma = \infty$ the condition reads $R > P$.

Examples:

- well-mixed population of size $N$ with death–birth updating (the page assumes $N \ge 3$) or birth–death updating: $\sigma = (N-2)/N$, which tends to $1$ as $N \to \infty$, recovering risk dominance $R + S > T + P$;
- regular graph of degree $k \ge 2$ on $N \gg k$ vertices with death–birth updating and low mutation: $\sigma = (k+1)/(k-1)$.

## Remarks

**The source's version.** Tarnita, Ohtsuki, Antal, Fu and Nowak state, with payoff matrix entries $a, b, c, d$ (the page's $R, S, T, P$), that for a given population structure and update rule satisfying (1) the transition probabilities have derivatives of all orders at $w = 0$, (2) the update rule treats the two strategies symmetrically and (3) strategy B is not favored over strategy A in the game with matrix $\begin{pmatrix}0&1\\0&0\end{pmatrix}$, the weak-selection condition for A to be favored over B takes the one-parameter form $\sigma a+b>c+\sigma d$ (5), with σ a function of the model and its dynamics, that is, of the population structure, the update rule and the mutation rates, but independent of the payoff matrix entries $a, b, c, d$ (Section 2, Theorem). σ may also be infinite (when $k'$ = 0), in which case the condition for A to be favored over B is then simply $a > d$ (Section 3.2). The source states the theorem without the assumption above. Of the condition: A is called selected over B when it has the larger abundance under the stationary distribution of the mutation-selection process (Section 1), and, for weak selection, condition (9) for A to be favored over B turns into $\sum_S x_S \pi_S^{(1)} > 0$. (12) (Section 3.1), where $x_S$ is the frequency of $A$ in state $S$ and $\pi_S^{(1)} = d\pi_S/dw$ at $w = 0$.

Of the meaning of σ: for σ > 1 the diagonal entries $a$ and $d$ of the payoff matrix matter more than its off-diagonal entries $b$ and $c$ (Section 1), and the one parameter σ measures how much more (σ > 1) or less (σ < 1) likely it is for individuals with the same strategy to interact than for individuals with distinct strategies (Section 6). The examples are their Eq. (22), which they obtain for DB and for BD updating under weak selection at any mutation rate (Section 5.1), and Eq. (27), valid under weak selection, low mutation and a large population size, $N \gg k$ (Section 5.2.3).

## Sources

- M. A. Nowak, C. E. Tarnita, T. Antal, "Evolutionary dynamics in structured populations", Philosophical Transactions of the Royal Society B 365 (2010) 19–30, <https://doi.org/10.1098/rstb.2009.0215>, §3, Eq. (3.1) (PMC2842709).
- C. E. Tarnita, H. Ohtsuki, T. Antal, F. Fu, M. A. Nowak, "Strategy selection in structured populations", Journal of Theoretical Biology 259 (2009) 570–581, Section 1; Section 2, Theorem and Eq. (5); Section 3.1, Eq. (12); Section 3.2; Section 5.1, Eq. (22); Section 5.2.3, Eq. (27); Section 6, <https://doi.org/10.1016/j.jtbi.2009.03.035>, read in the author manuscript (PMC2710410).
