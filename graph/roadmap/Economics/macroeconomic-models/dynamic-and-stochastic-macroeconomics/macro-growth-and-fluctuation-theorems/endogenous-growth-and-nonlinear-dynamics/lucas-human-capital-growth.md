# Lucas human-capital balanced growth

In the two-sector model where human capital grows linearly in schooling time and average human capital raises everyone's productivity, there is a balanced growth path with constant time allocation, and the external effect makes equilibrium growth fall below optimal growth.

**Setting.** Population $N_t$ grows at rate $\lambda_N\ge0$. Each worker with human capital $h$ spends a fraction $u\in(0,1)$ of time producing and $1-u$ accumulating skills, $\dot h=\delta(1-u)h$ with $\delta>0$. Output is

$$
N_tc_t+\dot K_t=AK_t^{\beta}(u_tN_th_t)^{1-\beta}h_{a,t}^{\gamma},
$$

with $A>0$, $0<\beta<1$, $\gamma\ge0$, where $h_a$ is average human capital. Preferences are $\int_0^\infty e^{-\rho t}N_t\frac{c_t^{1-\sigma}-1}{1-\sigma}\,dt$, $\sigma>0$ (read as $\log c_t$ at $\sigma=1$), and $K_0,h_0>0$. In equilibrium agents take $h_a$ as given and $h_a=h$; the planner internalizes it. Assume $\delta>\rho-\lambda_N$, $\sigma(1-\beta+\gamma)>\gamma$, and parameters such that the implied time allocations lie in $(0,1)$ and utility is finite.

**Theorem (Lucas 1988).** The equilibrium and the optimum each have a unique balanced growth path with constant $u$; the economy is on it from date $0$ only if the initial stocks $K_0,h_0$ are compatible with it. Human capital grows at

$$
\nu=\frac{(1-\beta)\big(\delta-(\rho-\lambda_N)\big)}{\sigma(1-\beta+\gamma)-\gamma}\quad\text{(equilibrium)},\qquad \nu^{*}=\frac{1}{\sigma}\Big(\delta-\frac{1-\beta}{1-\beta+\gamma}(\rho-\lambda_N)\Big)\quad\text{(optimum)},
$$

consumption and capital per worker grow at $\frac{1-\beta+\gamma}{1-\beta}$ times the human-capital rate, and $\nu<\nu^*$ whenever $\gamma>0$; the two coincide when $\gamma=0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Write the current-value Hamiltonian with costates for $K$ and $h$, with and without internalizing $h_a=h$.
- Impose balanced growth: constant $u$, a constant output-capital ratio, and equal growth of $c$ and $K/N$ at $\frac{1-\beta+\gamma}{1-\beta}\nu$.
- The costate equation for $h$ together with the consumption Euler equation gives one linear equation in $\nu$ in each regime; solving yields $\nu$ and $\nu^*$, and the comparison reduces to $\gamma>0$.

## Sources

- [Lucas, On the mechanics of economic development, Journal of Monetary Economics 22 (1988)](https://doi.org/10.1016/0304-3932(88)90168-7)
