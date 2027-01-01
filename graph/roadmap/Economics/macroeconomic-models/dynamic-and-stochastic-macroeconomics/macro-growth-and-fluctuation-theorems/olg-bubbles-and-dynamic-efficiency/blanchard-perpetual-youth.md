# Blanchard perpetual-youth aggregate consumption

With fair annuities and logarithmic utility, aggregate consumption is proportional to total wealth. If the constant probability of death is positive, its growth falls with financial wealth, government debt is net wealth, and steady-state interest exceeds the rate of time preference when financial wealth is positive; without mortality these three effects disappear.

**Setting.** Time is continuous. Each agent dies at Poisson rate $p\ge0$ and a cohort of size $p$ is born each instant, so population is constant at one. Agents have utility $\int_0^\infty e^{-\theta s}\log c\,ds$ before death, with $\theta>0$, earn the same nonfinancial income $y_t$ at every age, and hold actuarially fair annuities paying $r_t+p$ on financial wealth; newborns have zero financial wealth. Let $A_t$ be aggregate financial wealth and $H_t=\int_t^\infty y_s e^{-\int_t^s(r_\tau+p)d\tau}ds$ human wealth per agent.

**Theorem (Blanchard 1985).**

1. If human wealth is finite and annuity-financed plans satisfy the no-Ponzi condition, an individual with financial wealth $a_t$ consumes $(p+\theta)(a_t+H_t)$. Aggregating gives $C_t=(p+\theta)(A_t+H_t)$.
2. Aggregate consumption evolves as

    $$
    \dot C_t=(r_t-\theta)C_t-p(p+\theta)A_t .
    $$

3. In a steady state with $\dot C=0$, $p>0$ and $A>0$, the interest rate satisfies $r>\theta$.
4. If $p>0$, replacing lump-sum taxes now by taxes later with the same present value at rate $r$ raises $A+H$, so government debt is net wealth; if $p=0$, $A+H$ is unchanged.

**Proof.** Log utility with effective discount $\theta+p$ gives $c=(p+\theta)(a+h)$, which aggregates because $H$ is the same for all agents. Aggregate dynamics are $\dot A=r A+y-C$ (annuity income $(r+p)A$ minus wealth $pA$ of those who die) and $\dot H=(r+p)H-y$; substituting $A+H=C/(p+\theta)$ into $\dot C=(p+\theta)(\dot A+\dot H)$ gives part 2. Part 3 follows from $(r-\theta)C=p(p+\theta)A>0$. Part 4: deferred taxes are discounted at $r+p>r$ in $H$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Blanchard (1985), Debt, Deficits, and Finite Horizons, Journal of Political Economy 93(2), 223-247](https://doi.org/10.1086/261297)
