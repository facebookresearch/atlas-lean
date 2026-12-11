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

**The source's version.** Tarnita, Ohtsuki, Antal, Fu and Nowak state, with payoff matrix entries $a, b, c, d$ (the page's $R, S, T, P$): "Consider a population structure and an update rule such that 1. the transition probabilities are infinitely differentiable at $w = 0$ 2. the update rule is symmetric for the two strategies and 3. in the game given by the matrix $\begin{pmatrix}0&1\\0&0\end{pmatrix}$, strategy A is not disfavored. Then, in the limit of weak selection, the condition that strategy A is favored over strategy B is a one parameter condition: $\sigma a+b>c+\sigma d$ (5) where σ depends on the model and the dynamics (population structure, update rule, the mutation rates) but not on the entries of the payoff matrix, $a, b, c, d$." (Section 2, Theorem). Of an infinite σ they write: "Note that σ could also be infinite (if $k'$ = 0) and then the condition that A is favored over B reduces to $a > d$." (Section 3.2). The source states the theorem without the assumption above. Of the condition: "We say that strategy A is selected over strategy B, if it is more abundant in the stationary distribution of the mutation-selection process." (Section 1), and "Thus, in the limit of weak selection, the condition (9) that A is favored over B becomes $\sum_S x_S \pi_S^{(1)} > 0$. (12)" (Section 3.1), where $x_S$ is the frequency of $A$ in state $S$ and $\pi_S^{(1)} = d\pi_S/dw$ at $w = 0$.

Of the meaning of σ: "If σ > 1 then the diagonal entries of the payoff matrix, $a$ and $d$, are more important than the off-diagonal entries, $b$ and $c$." (Section 1), and "The single parameter, σ, quantifies the degree to which individuals using the same strategy are more likely (σ > 1) or less likely (σ < 1) to interact than individuals using different strategies." (Section 6). The examples are their Eq. (22), "For both DB and BD updating we find for weak selection and any mutation rate" (Section 5.1), and Eq. (27), which "holds for weak selection, low mutation and large population size, $N \gg k$" (Section 5.2.3).

## Sources

- M. A. Nowak, C. E. Tarnita, T. Antal, "Evolutionary dynamics in structured populations", Philosophical Transactions of the Royal Society B 365 (2010) 19–30, <https://doi.org/10.1098/rstb.2009.0215>, §3, Eq. (3.1) (PMC2842709).
- C. E. Tarnita, H. Ohtsuki, T. Antal, F. Fu, M. A. Nowak, "Strategy selection in structured populations", Journal of Theoretical Biology 259 (2009) 570–581, Section 1; Section 2, Theorem and Eq. (5); Section 3.1, Eq. (12); Section 3.2; Section 5.1, Eq. (22); Section 5.2.3, Eq. (27); Section 6, <https://doi.org/10.1016/j.jtbi.2009.03.035>, read in the author manuscript (PMC2710410).
