# Corrected scale reduction in terms of the between-to-within ratio

Let $m\ge 2$ chains each have $n\ge 2$ retained real observations. Write $B$ and $W$ for the between-chain and within-chain mean squares, respectively. Suppose $W>0$, the estimated variance $D$ of the corrected squared scale is positive and the estimated degrees of freedom $\mathrm{df}$ exceed $2$. Then the Gelman–Rubin corrected factor satisfies

$$\sqrt{\widehat R}=\sqrt{\left(\frac{n-1}{n}+\frac{m+1}{mn}\frac BW\right)\frac{\mathrm{df}}{\mathrm{df}-2}}.$$

## Depends on

- [Gelman–Rubin variance estimate](variance-estimate.md)
- [Gelman–Rubin corrected potential scale reduction factor](corrected-factor.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

None.

## Sources

- A. Gelman and D. B. Rubin, [*Inference from Iterative Simulation Using Multiple Sequences*](https://sites.stat.columbia.edu/gelman/research/published/itsim.pdf), Statistical Science 7 (1992), 457–472 (published article, Gelman’s Columbia copy), §3.7, p. 465, (20), both forms of the corrected factor, with (3) on p. 461 and (12) on p. 463.
