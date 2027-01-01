# Dufresne-Gerber ruin for diffusion-perturbed compound Poisson

When the classical surplus is perturbed by Brownian motion, each record low splits into an exponential diffusion part and a claim part, giving a compound geometric formula for survival and a split of ruin into oscillation and claim ruin.

**Setting.** Let $U_t=u+ct-\sum_{i=1}^{N_t}X_i+\sigma W_t$ with the classical ingredients ($\lambda>0$, claims with distribution $F$ and mean $\mu$, $c=(1+\theta)\lambda\mu$, $\theta>0$) and an independent standard Brownian motion $W$ with $\sigma>0$. Let $F_I$ be the integrated tail of $F$ and $H(x)=1-e^{-2cx/\sigma^2}$ for $x\ge 0$.

**Theorem (Dufresne and Gerber 1991).** The ruin probability decomposes as $\psi(u)=\psi_d(u)+\psi_s(u)$ into ruin by oscillation (the surplus creeps through $0$) and ruin by a claim, with $\psi_d(0)=1$ and $\psi_s(0)=0$, and for $u\ge 0$

$$
1-\psi(u)=\sum_{n=0}^\infty\frac{\theta}{1+\theta}\Big(\frac{1}{1+\theta}\Big)^n\big(H^{*(n+1)}*F_I^{*n}\big)(u).
$$

Equivalently, the maximal aggregate loss is a geometric number of i.i.d. record lows, each the sum of an exponential diffusion ladder height with law $H$ and a claim ladder height with law $F_I$, plus one final diffusion ladder height.

## Expansion

- Show the diffusion-driven drop to a new minimum before the next claim-driven record is exponential with rate $2c/\sigma^2$.
- Show each claim-driven record drop has law $F_I$ and occurs with probability $1/(1+\theta)$ per record, as in the unperturbed model.
- Assemble the compound geometric representation by the strong Markov property and separate the events of creeping and of a jump across $0$.

## Depends on

- [Ladder-height (integrated-tail) distribution](ladder-height-distribution.md)

## Proof depends on

- [Pollaczek-Khinchine formula for the ruin probability](pollaczek-khinchine-ruin-formula.md)

## Sources

- [F. Dufresne, H. U. Gerber, Risk theory for the compound Poisson process that is perturbed by diffusion, Insurance: Mathematics and Economics 10 (1991) 51–59](https://doi.org/10.1016/0167-6687(91)90023-q)
