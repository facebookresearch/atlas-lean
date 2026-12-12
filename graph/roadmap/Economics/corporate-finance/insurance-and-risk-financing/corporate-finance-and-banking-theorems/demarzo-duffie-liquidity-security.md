# DeMarzo-Duffie liquidity-based security design

An impatient issuer who learns private information after designing a security signals quality by retaining part of the issue, facing a strictly downward-sloping demand curve in the separating equilibrium.

**Setting.** An issuer holds assets paying $Y\ge 0$ at date $1$ and discounts retained cash flows by $\delta\in(0,1)$, while risk-neutral uninformed buyers do not discount. At date $0$ she designs a monotone security $\phi(Y)$ (see the companion definition). She then privately observes a signal and learns $f=E[\phi(Y)\mid\text{signal}]\in[f_0,f_1]$ with $f_0>0$, and chooses a fraction $q\in[0,1]$ of the security to sell at a price set by buyers.

**Theorem (DeMarzo and Duffie 1999).**

1. In the separating equilibrium in which the lowest type sells everything, the issuer of type $f$ sells

    $$
    q(f)=\Big(\frac{f}{f_0}\Big)^{-1/(1-\delta)},
    $$

    at price $P(q)=f_0\,q^{\delta-1}$, and her gain from selling is $(1-\delta)\,f_0^{1/(1-\delta)}\,f^{-\delta/(1-\delta)}$.
2. Retention $1-q(f)$ is strictly increasing in $f$, so better types retain more.

## Expansion

- Solve the issuer's quantity choice $\max_q q(P(q)-\delta f)$ and impose $P(q(f))=f$ to obtain the demand-curve ODE.
- Integrate with the boundary condition $q(f_0)=1$ and refine away other separating equilibria.
- Express the ex ante payoff of a design in terms of the conditional values $f$ and show that debt minimizes the information sensitivity under the worst-case condition.

## Depends on

- [Monotone security](monotone-security.md)

## Proof depends on

None.

## Sources

- [P. DeMarzo, D. Duffie, A Liquidity-based Model of Security Design, Econometrica 67 (1999) 65–99](https://doi.org/10.1111/1468-0262.00004)
