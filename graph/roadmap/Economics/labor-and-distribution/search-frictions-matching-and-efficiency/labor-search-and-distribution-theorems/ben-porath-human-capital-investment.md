# Ben-Porath life-cycle human capital investment

With human capital produced from time and existing capital over a finite working life, the marginal value of human capital falls to zero at retirement, investment declines with age on the final phase in which the worker also earns, and with depreciation earnings peak strictly before retirement. Earlier the worker may invest all human capital, and investment then need not decline.

**Setting.** Over $[0,T]$, human capital $H_t>0$ evolves by $\dot H_t=\beta_0K_t^{\alpha}-\delta H_t$, where $K_t=s_tH_t$ is capital devoted to investment, $s_t\in[0,1]$ is the investment time share, $\beta_0>0$, $\alpha\in(0,1)$ and $\delta\ge0$. Earnings are $E_t=R(H_t-K_t)$ with rental rate $R>0$, and the worker maximizes $\int_0^Te^{-rt}E_t\,dt$ with $r>0$.

**Theorem (Ben-Porath 1967).** The optimum has a terminal interior phase on $t_1<t<T$ on which $0<s_t<1$. The marginal value of human capital on that phase, continuously extended to $T$, is

$$
\mu_t=\frac{R}{r+\delta}\left(1-e^{-(r+\delta)(T-t)}\right),
$$

and investment is

$$
K_t=\left(\frac{\alpha\beta_0\mu_t}{R}\right)^{1/(1-\alpha)},
$$

strictly decreasing with $K_T=0$; any earlier phase has $s_t=1$. If $\delta>0$, earnings attain their maximum strictly before $T$.

## Expansion

- Form the current-value Hamiltonian with control $K\in[0,H]$ and costate $\mu$; on the interior phase the costate equation $\dot\mu=(r+\delta)\mu-R$ with $\mu_T=0$ gives the formula.
- The interior first-order condition $R=\mu\alpha\beta_0K^{\alpha-1}$ gives $K_t$, decreasing because $\mu_t$ decreases.
- Show the constraint $K\le H$ can bind only on an initial interval, giving the specialization phase.
- Near $T$, $\dot K_T=0$ and $\dot H_T=-\delta H_T$, so $\dot E_T<0$ when $\delta>0$.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Current-value Hamiltonian](../../../environmental-and-resource-economics/climate-economy-models/current-value-hamiltonian.md), an example from a different model, one of climate and economy

## Sources

- [Ben-Porath (1967), The Production of Human Capital and the Life Cycle of Earnings, Journal of Political Economy 75, 352-365](https://doi.org/10.1086/259291)
