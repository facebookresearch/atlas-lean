# Sobolev's axiomatization of the prenucleolus

Sobolev characterized the prenucleolus as the only single-valued, covariant and anonymous solution of TU games that is consistent in the sense of the Davis-Maschler reduced game, over an infinite universe of potential players.

**Setting.** Let $U$ be an infinite set of potential players and $\Gamma_U$ the class of TU games $(N,v)$ with $N\subseteq U$ finite nonempty and $v(\emptyset)=0$. A solution $\sigma$ assigns to each game a set $\sigma(N,v)\subseteq\{x\in\mathbb{R}^N:x(N)\le v(N)\}$. The prenucleolus $\nu^*(N,v)$ is the unique efficient $x$ ($x(N)=v(N)$) lexicographically minimizing the nonincreasingly ordered vector of excesses $v(S)-x(S)$, $S\subseteq N$. For $x\in\mathbb{R}^N$ and nonempty $S\subseteq N$, the Davis-Maschler reduced game $(S,v_{S,x})$ is

$$
v_{S,x}(T)=\begin{cases}0, & T=\emptyset,\\ v(N)-x(N\setminus S), & T=S,\\ \max_{Q\subseteq N\setminus S}\bigl(v(T\cup Q)-x(Q)\bigr), & \emptyset\ne T\subsetneq S.\end{cases}
$$

The axioms are: single-valuedness ($|\sigma(N,v)|=1$); covariance ($\sigma(N,\alpha v+\beta)=\alpha\sigma(N,v)+\beta$ for $\alpha>0$, $\beta\in\mathbb{R}^N$, where $(\alpha v+\beta)(S)=\alpha v(S)+\beta(S)$); anonymity (for every injection $\pi:N\to U$, $\sigma(\pi N,\pi v)=\pi\sigma(N,v)$ with $\pi v(\pi S)=v(S)$); and the reduced game property (if $x\in\sigma(N,v)$ and $\emptyset\ne S\subseteq N$ then $x_S\in\sigma(S,v_{S,x})$).

**Theorem (Sobolev 1975).** The prenucleolus is the unique solution on $\Gamma_U$ satisfying single-valuedness, covariance, anonymity and the reduced game property.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Kohlberg's criterion characterizes the prenucleolus by balancedness of the collections of coalitions with large excess; it yields covariance, anonymity and the reduced game property.
- For uniqueness, given $x=\sigma(N,v)$, use the infinite universe to embed $(N,v)$ in a larger symmetric extension where anonymity and covariance force $\sigma$ to agree with the prenucleolus.
- The reduced game property applied to the extension returns to $(N,v)$, giving $x=\nu^*(N,v)$.

## Sources

- Sobolev, A. I. (1975). The characterization of optimality principles in cooperative games by functional equations. In N. N. Vorob'ev (ed.), Mathematical Methods in the Social Sciences 6, Vilnius (in Russian). No stable digital record of this paper is available.
- Related record (not the original paper): Peleg, B. (1986). On the reduced game property and its converse. International Journal of Game Theory 15, 187-200, which develops the Davis-Maschler reduced game property used here. [doi:10.1007/bf01769258](https://doi.org/10.1007/bf01769258)
