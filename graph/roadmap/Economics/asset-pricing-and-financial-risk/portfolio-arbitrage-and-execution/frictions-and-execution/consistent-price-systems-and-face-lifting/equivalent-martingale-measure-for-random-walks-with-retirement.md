# Every random walk with retirement has an equivalent martingale measure

For every [random walk with retirement](random-walk-with-retirement.md) $(X_n)_{n \ge 0}$ on $(\Omega, \mathcal G, (\mathcal G_n), P)$ there is a probability measure $Q$ on $\mathcal G$ with the same null sets as $P$ under which $X$ is a [martingale](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md) with respect to $(\mathcal G_n)$.

## Depends on

- [Random walk with retirement](random-walk-with-retirement.md)
- [Martingales, submartingales and supermartingales](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Martingale measures for a random walk with retirement](martingale-measures-for-random-walks-with-retirement.md)

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Corollary 2.5 (apply Lemma 2.4 with $\alpha_n \equiv 1/2$; then $\prod_{i \le n}(1 - \alpha_i) = 2^{-n}$, so part 2 of the linked lemma applies, and part 1 gives the equivalent measure).
