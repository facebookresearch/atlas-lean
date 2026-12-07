# Rational-time test for open-set hits

Let $E$ be a metric space, let $O\subseteq E$ be open, and let $x:[0,\infty)\to E$ be right-continuous. With $h_O(x)=\inf\{s\ge 0:x(s)\in O\}$ and $\inf\varnothing=+\infty$, for every finite $t\ge 0$ one has

$$h_O(x)<t\quad\Longleftrightarrow\quad x(q)\in O\text{ for some }q\in\mathbb Q\cap[0,t).$$

Indeed, if $h_O(x)<t$, there is an $s<t$ with $x(s)\in O$. Openness and right-continuity keep $x$ in $O$ on some interval $[s,s+\delta)$ with $\delta>0$. Choose a rational in $(s,\min(t,s+\delta))$. Conversely a rational hit before $t$ bounds the infimum by a number strictly less than $t$. For $t=0$ both conditions are false. Taking the union over finite integer horizons also detects whether $h_O(x)<+\infty$.

For a right-continuous process $X$ adapted to a [filtration](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md), the pathwise test gives

$$\{h_O(X)<t\}=\bigcup_{q\in\mathbb Q\cap[0,t)}\{X_q\in O\}\in\mathcal F_t,$$

using the Borel sigma-algebra of $E$. Each event belongs to $\mathcal F_q\subseteq\mathcal F_t$, and the union is countable. No right-continuity of the filtration is needed for this strict event.

## Depends on

- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Sources

- Klaus Ritter, [*Stochastic Differential Equations*](https://math.rptu.de/fileadmin/AG_Computational_Stochastics/Files_of_Lectures/sde_2019.pdf), Kaiserslautern, winter semester 2018/19, §II.1, p. 23, Definition 8 and Theorem 9(i), including the rational-time identity. The same argument uses only the metric topology of the state space.
