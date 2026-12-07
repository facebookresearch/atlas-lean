# Almost-sure gain window for SIRD linear control

This page asks which constant gains of a linear feedback policy drive the infected count to zero with probability one. The setting is a discrete-time SIRD model whose infection growth, control effectiveness and death rate are uncertain. The page also asks whether those gains keep the infected count below its initial value.

**Setting.** In discrete time $k=0,1,\dots$ (days) let $S,I,R,D$ be susceptible, infected, recovered and deceased counts, with $S(0)=S_0$, $I(0)=I_0>0$, $R(0)=D(0)=0$ and $I_0\delta_{\max}<S_0$. The uncertain SIRD model is

$$S(k+1)=S(k)-\delta(k)I(k),\quad I(k+1)=(1+\delta(k))I(k)-v(k)u(k)-d_I(k)I(k),$$

$$R(k+1)=R(k)+v(k)u(k),\quad D(k+1)=D(k)+d_I(k)I(k),$$

where the growth rate of undetected or asymptomatic infections $\delta(k)\in[0,\delta_{\max}]$, the control effectiveness $v(k)\in[v_{\min},v_{\max}]\subseteq(0,1]$ and the death rate $d_I(k)\in[0,d_{\max}]$, $d_{\max}<1$, are mutually independent i.i.d. sequences with arbitrary laws on these ranges (endpoints in the support). The control is a linear feedback $u(k)=KI(k)$ with gain $K\ge0$, the intensity of treatment or non-pharmaceutical intervention.

**Theorem.** (Almost sure control.) If $\delta_{\max}<v_{\min}(1-d_{\max})/v_{\max}$ and $\frac{\delta_{\max}}{v_{\min}}<K<\frac{1-d_{\max}}{v_{\max}}$, then $I(k)/I_0\to0$ almost surely and $I(k)<I_0$ for all $k\ge1$ almost surely (the source prints "for all $k$", but $I(0)=I_0$); at the boundary gain $K=\delta_{\max}/v_{\min}$ one still has $I(k)\le I_0$.

The lower end of the window guarantees that treatment outpaces new infections. The upper end keeps $I(k)$ nonnegative, so the control never removes more infected than exist.

## Expansion

Under linear feedback the infected count is a product of i.i.d. multipliers,

$$I(k)=I_0\prod_{j=0}^{k-1}\big(1+\delta(j)-v(j)K-d_I(j)\big).$$

If $K>\delta_{\max}/v_{\min}$, every multiplier is at most $1+\delta_{\max}-v_{\min}K<1$. If $K<(1-d_{\max})/v_{\max}$, every multiplier is positive. Almost-sure decay to zero then follows (indeed geometric decay). The remaining compartments are recovered by telescoping sums of $I$, which are bounded because $\sum_k I(k)<\infty$. The quantity $\delta(k)(S+I)/S$ divided by $v(k)K+d_I(k)$ plays the role of a time-varying reproduction ratio. The gain conditions control the multipliers $1+\delta-vK-d_I$ directly. They do not keep this ratio below one, because of the factor $(S+I)/S>1$ (for example with $d_I\equiv0$ and $K$ just above $\delta_{\max}/v_{\min}$).

## Sources

- Chung-Han Hsieh, "On Control of Epidemics with Application to COVID-19", arXiv:2011.00790 (2020): Section 4.1, Theorem (Asymptotic Behavior and Boundedness on Infected Cases). <https://doi.org/10.48550/arXiv.2011.00790> Published version: IEEE Access, vol. 9, pp. 167948-167958, 2021, <https://doi.org/10.1109/ACCESS.2021.3136191>.
