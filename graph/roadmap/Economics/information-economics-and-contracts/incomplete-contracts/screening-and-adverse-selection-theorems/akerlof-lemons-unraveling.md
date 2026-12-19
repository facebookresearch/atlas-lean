# Akerlof market for lemons unraveling

When sellers know the quality of their goods and buyers know only the average quality offered, adverse selection can destroy a market entirely: in Akerlof's uniform example no positive price sustains trade even though every car is worth more to buyers than to sellers.

**Setting.** Each seller owns one car of quality $x$, distributed uniformly on $[0,2]$, and values it at $x$. Buyers are numerous and risk neutral, value a car of quality $x$ at $\frac32x$, and observe only the price. At price $p>0$ the cars offered are those with $x\le p$, of average quality $\mu(p)=\mathbb{E}[x\mid x\le p]=\frac12\min(p,2)$. Buyers purchase at $p$ only if $\frac32\mu(p)\ge p$.

**Theorem (Akerlof 1970).** For every price $p>0$,

$$
\tfrac32\,\mu(p)<p,
$$

so buyers demand no cars at any positive price and no equilibrium has a positive volume of trade, although buyers value every car of quality $x>0$ strictly above its seller's valuation.

More generally, if quality has distribution $G$ on $[0,\bar x]$ with $G(p)>0$ for all $p>0$ and buyers value quality $x$ at $bx$ with $b>1$, trade at price $p>0$ is possible only if $b\,\mathbb{E}[x\mid x\le p]\ge p$, and the market unravels completely if and only if this fails for every $p>0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Akerlof (1970), The Market for "Lemons": Quality Uncertainty and the Market Mechanism, Quarterly Journal of Economics 84, 488](https://doi.org/10.2307/1879431)
