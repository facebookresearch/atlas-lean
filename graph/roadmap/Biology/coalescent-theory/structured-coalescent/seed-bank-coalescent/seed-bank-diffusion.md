# Seed-bank diffusion

Fix real parameters $c,K>0$ and an initial point $(x,y)\in[0,1]^2$. A Wright–Fisher diffusion with seed-bank component is a diffusion $(X_t,Y_t)_{t\ge0}$ taking values in $[0,1]^2$, started at $(X_0,Y_0)=(x,y)$, and satisfying

$$
\begin{aligned}
dX_t&=c(Y_t-X_t)\,dt+\sqrt{X_t(1-X_t)}\,dB_t,\\
dY_t&=cK(X_t-Y_t)\,dt,
\end{aligned}
$$

where $(B_t)_{t\ge0}$ is a [standard Brownian motion](../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-standard-brownian-motion.md).

## Depends on

- [Existence of Brownian motion](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Standard Brownian motion](../../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-standard-brownian-motion.md)
- [Wright–Fisher model with a geometric seed bank](wright-fisher-model-with-geometric-seed-bank.md)

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, “A new coalescent for seed-bank models”, Ann. Appl. Probab. 26(2) (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, <https://arxiv.org/abs/1411.4747>, Section 2.1, Corollary 2.5 and its displayed system of stochastic differential equations.
