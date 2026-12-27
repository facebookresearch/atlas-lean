# Elliptical potential lemma

Let $d \ge 1$, let $V_0 \in \mathbb{R}^{d \times d}$ be symmetric positive definite, let $L \in \mathbb{R}$ (Lattimore and Szepesvári assume $L \ge 0$; dropping $L \ge 0$ is derived here), let $a_1, \dots, a_n \in \mathbb{R}^d$ satisfy $\lVert a_t \rVert_2^2 \le L^2$, and let $V_t = V_0 + \sum_{s \le t} a_s a_s^{\mathsf T}$. Then

$$\sum_{t=1}^n \min\big(1, \lVert a_t \rVert_{V_{t-1}^{-1}}^2\big) \le 2 \log \frac{\det V_n}{\det V_0} \le 2d \log\Big(\frac{\operatorname{trace} V_0 + n L^2}{d \det(V_0)^{1/d}}\Big).$$

## Related topics

- [Regret of LinUCB when the confidence sets contain the parameter](regret-of-linucb-on-the-confidence-event.md)

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), Lemma 19.4. <https://tor-lattimore.com/downloads/book/book.pdf>
