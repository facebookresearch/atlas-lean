# In-mean gain window for SIRD linear control

This page asks which constant gains of a linear feedback policy drive the expected infected count to zero. The setting is a discrete-time SIRD model whose infection growth, control effectiveness and death rate are uncertain. The page also asks whether those gains keep the expected count at or below its initial value.

**Setting.** In discrete time $k=0,1,\dots$ (days) let $S,I,R,D$ be susceptible, infected, recovered and deceased counts, with $S(0)=S_0$, $I(0)=I_0>0$, $R(0)=D(0)=0$ and $I_0\delta_{\max}<S_0$. The uncertain SIRD model is

$$S(k+1)=S(k)-\delta(k)I(k),\quad I(k+1)=(1+\delta(k))I(k)-v(k)u(k)-d_I(k)I(k),$$

$$R(k+1)=R(k)+v(k)u(k),\quad D(k+1)=D(k)+d_I(k)I(k),$$

where the growth rate of undetected or asymptomatic infections $\delta(k)\in[0,\delta_{\max}]$, the control effectiveness $v(k)\in[v_{\min},v_{\max}]\subseteq(0,1]$ and the death rate $d_I(k)\in[0,d_{\max}]$, $d_{\max}<1$, are mutually independent i.i.d. sequences with arbitrary laws on these ranges (endpoints in the support). Write $\bar\delta=\mathbb{E}[\delta(k)]$, $\bar v=\mathbb{E}[v(k)]$ and $\bar d_I=\mathbb{E}[d_I(k)]$ for their means. The control is a linear feedback $u(k)=KI(k)$ with gain $K\ge0$, the intensity of treatment or non-pharmaceutical intervention.

**Theorem.** (Control in mean.) If $\bar\delta<(1-d_{\max})\bar v/v_{\max}$ and $\frac{\bar\delta-\bar d_I}{\bar v}<K<\frac{1-d_{\max}}{v_{\max}}$, then $\mathbb{E}[I(k)]/I_0\to0$ and $\mathbb{E}[I(k)]\le I_0$ for all $k$; at $K=(\bar\delta-\bar d_I)/\bar v$, $\mathbb{E}[I(k)]=I_0$ for all $k$.

The lower end of the window guarantees that treatment outpaces new infections. The upper end keeps $I(k)$ nonnegative, so the control never removes more infected than exist.

## Expansion

Under linear feedback the infected count is a product of i.i.d. multipliers,

$$I(k)=I_0\prod_{j=0}^{k-1}\big(1+\delta(j)-v(j)K-d_I(j)\big).$$

If $K<(1-d_{\max})/v_{\max}$, every multiplier is positive. In mean, independence gives $\mathbb{E}[I(k)]=I_0(1+\bar\delta-\bar vK-\bar d_I)^k$, which decays exactly when $K>(\bar\delta-\bar d_I)/\bar v$.

## Sources

- Chung-Han Hsieh, "On Control of Epidemics with Application to COVID-19", arXiv:2011.00790 (2020): Section 5.1, Theorem (Control of Expected Infected Cases). <https://doi.org/10.48550/arXiv.2011.00790> Published version: IEEE Access, vol. 9, pp. 167948-167958, 2021, <https://doi.org/10.1109/ACCESS.2021.3136191>.
