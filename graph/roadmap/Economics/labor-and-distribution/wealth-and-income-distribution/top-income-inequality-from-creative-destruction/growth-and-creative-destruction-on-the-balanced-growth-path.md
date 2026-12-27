
# Growth and creative destruction on the balanced growth path

In the general equilibrium of the source, a fixed population $\bar N$ consists of production workers $L_t$, researchers $R_t$ and a unit measure of entrepreneurs, so $L_t + R_t + 1 = \bar N$; write $\bar L = \bar N - 1$. Researchers find new ideas at Poisson rate $\lambda > 0$ each, and a fraction $\bar z \in [0, 1)$ of new ideas is blocked. Each implemented idea moves every variety up the quality ladder by the factor $\gamma > 1$, so the rung $n_t$ satisfies $\dot n_t = \lambda (1 - \bar z) R_t$, and the rate of creative destruction is $\delta_t = \dot n_t$. Output is $Y_t = \gamma^{n_t} X_t^\alpha L_t$, with $\alpha$ a constant and $X_t$ the mean of entrepreneurs' human capital.

If researchers are a constant share $R_t = \bar s \bar L$ with $0 < \bar s < 1$, and $X_t$ and $L_t$ are constant, then

$$\delta^* = \lambda (1 - \bar z)\, \bar s \bar L, \qquad g_y^* = \frac{\dot Y_t}{Y_t} = \lambda (1 - \bar z)\, \bar s \bar L \log \gamma.$$

## Depends on

- [Entrepreneurs with geometric Brownian productivity](entrepreneurs-with-geometric-brownian-productivity.md)

## Proof depends on

The proof is differentiation; it cites no outside theorem.

With $R_t = \bar s \bar L$, $\delta_t = \dot n_t = \lambda (1 - \bar z) \bar s \bar L$. With $X_t$ and $L_t$ constant, $\log Y_t = n_t \log \gamma + \text{const}$, so $\dot Y_t/Y_t = \dot n_t \log \gamma$. Since the population is fixed, output per person grows at the same rate.

## Sources
- C. I. Jones and J. Kim, "A Schumpeterian model of top income inequality", *Journal of Political Economy* 126(5):1785–1826, 2018, <https://doi.org/10.1086/699190> (version read: the published article on the first author's site, <https://web.stanford.edu/~chadj/inequality.pdf>): Section IV.D (the labor constraint (21) and the innovation rate (22) and (23)), Proposition 4 (the output equation (24)), and Proposition 5 with (28) and (29). This page takes the output equation (24) as given; Proposition 4 gives it for the monopolistically competitive equilibrium, under its assumption $\alpha = (1 - \theta)/\theta$, where $\theta \in (0, 1)$ is the exponent of the final-good aggregator (19).
