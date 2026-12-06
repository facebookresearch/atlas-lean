# Rescaling an approximating sequence

The [quantitative comparison](quantitative-bap-basis-characterization.md) uses truncations whose limit superior in norm is at most $\lambda$. To retain the bound at every index, multiply a truncation of larger norm by $\lambda$ divided by its norm. The multipliers tend to one, so the rescaling does not change the pointwise limit.

The same rescaling works directly with the compact-set definition of $\lambda$-BAP. If $E$ has $(\lambda+\eta)$-BAP for every $\eta>0$, fix a compact set $K\subset E$ and error $\varepsilon>0$. Put $M=\sup_{x\in K}\|x\|$, and choose $\eta>0$ with $\eta M/\lambda<\varepsilon/2$. Approximate on $K$ to within $\varepsilon/2$ by an operator of norm at most $\lambda+\eta$, then multiply it by $\lambda/(\lambda+\eta)$. The rescaled operator has norm at most $\lambda$, and the total error is less than $\varepsilon$.

## Sources

- J. Mujica and D. M. Vieira, [Schauder bases and the bounded approximation property in separable Banach spaces](https://doi.org/10.4064/sm196-1-1), *Studia Mathematica* 196(1) (2010), 1–12, the definition of $\lambda$-BAP on p. 2 and the asymptotic projection estimate on p. 7.
