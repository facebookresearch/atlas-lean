# DeMarzo-Duffie liquidity-based security design

An impatient issuer who learns private information after designing a security signals quality by retaining part of the issue. When her possible valuations of the security fill an interval, she faces a strictly downward-sloping demand curve in the separating equilibrium.

**Setting.** An issuer holds assets paying $Y\ge 0$ at date $1$ and discounts retained cash flows by $\delta\in(0,1)$, while risk-neutral uninformed buyers do not discount. At date $0$ she designs a monotone security $\phi(Y)$ (see the companion definition). She then privately observes a signal and learns $f=E[\phi(Y)\mid\text{signal}]\in[f_0,f_1]$ with $f_0>0$, where $f_0<f_1$ and the possible values fill the whole interval, and chooses a fraction $q\in[0,1]$ of the security to sell at a price $P(q)$ set by competitive buyers. In a separating equilibrium different types sell different quantities $q(f)$, and buyers pay $P(q(f))=f$.

**Theorem (DeMarzo and Duffie 1999).**

1. In the separating equilibrium in which the lowest type sells everything, the issuer of type $f$ sells

    $$
    q(f)=\Big(\frac{f}{f_0}\Big)^{-1/(1-\delta)},
    $$

    at the on-path price $P(q)=f_0\,q^{\delta-1}$, $q(f_1)\le q\le1$, and her gain from selling is $(1-\delta)\,f_0^{1/(1-\delta)}\,f^{-\delta/(1-\delta)}$.
2. Retention $1-q(f)$ is strictly increasing in $f$, so better types retain more.

## Expansion

- Solve the issuer's quantity choice $\max_q q(P(q)-\delta f)$ and impose $P(q(f))=f$ to obtain the demand-curve ODE. No smoothness has to be assumed: the maximum is convex in $f$ with slope $-\delta q(f)$ and equals $(1-\delta)f\,q(f)$, so $(1-\delta)f\,q'(f)=-q(f)$ for almost every $f$, and $q$ is Lipschitz.
- Integrate with the boundary condition $q(f_0)=1$, which holds because buyers never pay less than $f_0$. On an interval of types no other separating schedule is left; verify that no type gains by choosing another quantity in its range. With finitely many types there are others. For $\delta=\tfrac12$ and the two types $1$ and $2$, sales of $1$ and $\tfrac1{10}$ at the prices $1$ and $2$, with price $1$ at every other quantity, also separate.
- Express the ex ante payoff of a design in terms of the conditional values $f$ and show that debt minimizes the information sensitivity under the worst-case condition.

## Depends on

- [Monotone security](monotone-security.md)

## Proof depends on

None.

## Sources

- [P. DeMarzo, D. Duffie, A Liquidity-based Model of Security Design, Econometrica 67 (1999) 65–99](https://doi.org/10.1111/1468-0262.00004)
