# Every mixed strategy earns zero against the exponential resident

**Lemma (Maynard Smith, Sec. 3, pp. 214–215).** In the war of attrition with prize value $v>0$, each player chooses a nonnegative cost threshold. Both pay the smaller threshold, and the player with the larger threshold receives the prize; at a tie, each player has an equal chance of receiving it. Write $E(J,K)$ for the expected payoff to a player whose threshold is drawn from the probability law $J$ against an opponent whose threshold is drawn independently from $K$. Let $I$ be the law with density $\frac{1}{v}e^{-x/v}$ for $x\ge 0$. Then for every probability law $J$ on $[0,\infty)$,

$$
E(J,I)=E(I,I)=0.
$$

Each fixed threshold earns zero against $I$ by the substitution of eq. (4) into eq. (2) on p. 215. As explained in the paragraph following eq. (2) on p. 214, the payoff of a mixed strategy against $I$ is the average of these fixed-threshold payoffs. This average is zero, including when the averaging law is $I$ itself.

## Depends on

- [Payoff of a mixed strategy](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/war-of-attrition/payoff-of.md)
- [Exponential persistence strategy](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/war-of-attrition/exponential-strategy.md)

## Proof depends on

- [The exponential strategy equalizes payoffs](../../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/war-of-attrition/payoff-against-exponential.md)

## Sources

- J. Maynard Smith, The theory of games and the evolution of animal conflicts, J. Theor. Biol. 47 (1974), 209–221, Sec. 3, p. 214 (paragraph following eq. (2)) and p. 215 (substitution of eq. (4) into eq. (2)). <https://doi.org/10.1016/0022-5193(74)90110-6>
