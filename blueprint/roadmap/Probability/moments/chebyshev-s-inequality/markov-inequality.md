# Markov's inequality

Let $\mu$ be a measure on a measurable space $\alpha$ and let $f : \alpha \to \mathbb{R}$ be integrable with $f \ge 0$ almost everywhere. Then for every real $\varepsilon$,

$$
\varepsilon \, \mu(\{x : \varepsilon \le f(x)\}) \le \int f \, d\mu,
$$

where the measure of the set is taken as a real number (an infinite measure counting as $0$).

*Remark.* Chebyshev's inequality, the card's main statement, is Markov's inequality applied to $f = (X - EX)^2$ and $\varepsilon = c^2$, since $|X - EX| \ge c$ exactly when $(X - EX)^2 \ge c^2$.
