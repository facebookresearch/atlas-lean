# Bacaër–Gomes final size of epidemics with seasonality

In an SIR epidemic with periodic contact rate and periodic reproduction number $R_0=\bar\beta/\gamma$, the final size is at least $1-1/R_0$ whenever $R_0>1$, whatever the introduction time and initial size, and it tends to zero with the initial number infected when $R_0<1$; in general it depends on the introduction time.

Let $S'=-\beta(t)SI$, $I'=\beta(t)SI-\gamma I$ with $\gamma>0$ and $\beta$ continuous, positive and $T$-periodic with mean $\bar\beta=\frac1T\int_0^T\beta$, started at time $t_0$ from $S(t_0)=1-i_0$, $I(t_0)=i_0\in(0,1)$, and let $z(t_0,i_0)=1-S(\infty)$ be the final size. The periodic basic reproduction number of this one-infected-compartment model is $R_0=\bar\beta/\gamma$.

**Theorem (Bacaër and Gomes, 2009).** Under the hypotheses above, if $R_0>1$ then for all $t_0$ and all $i_0\in(0,1)$

$$
z(t_0,i_0)\ge 1-\frac{1}{R_0},
$$

and if $R_0<1$ there is a constant $C$ independent of $t_0$ with $z(t_0,i_0)\le Ci_0$; the bound uses that $S(\infty)>1/R_0$ would make the infected equation $I'\ge(\beta(t)S(\infty)-\gamma)I$ grow with positive Floquet exponent. The source also shows by example that $z$ depends on $t_0$, so the final size is not a function of $R_0$ alone.

## Depends on

None.

## Proof depends on

- [Floquet's theorem](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/floquet-s-theorem.md)
- [Final-size equation (Kermack–McKendrick 1927)](../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/final-size-eq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Seasonal SIR model, the periodic reproduction number of a scalar infected compartment, and the final size.
2. Lower bound $1-1/R_0$ by comparison with the linear periodic equation at susceptible level $S(\infty)$.
3. Upper bound for $R_0<1$ by exponential decay of infection and dependence of the final size on the introduction time.

## Sources

- [N. Bacaër and M. G. M. Gomes, *On the Final Size of Epidemics with Seasonality*, Bulletin of Mathematical Biology 71 (2009), 1954-1966](https://doi.org/10.1007/s11538-009-9433-7)
