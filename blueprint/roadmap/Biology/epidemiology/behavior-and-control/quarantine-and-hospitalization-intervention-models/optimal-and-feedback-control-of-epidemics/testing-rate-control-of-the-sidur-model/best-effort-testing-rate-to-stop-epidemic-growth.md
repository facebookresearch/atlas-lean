# Best-effort testing rate to stop epidemic growth

**Model (SIDUR).** A closed population of size $N$ is split into susceptible $x_S$, undetected infected $x_I$, detected (isolated) infected $x_D$, unidentified recovered $x_U$ and identified removed $x_R$. Only undetected infected individuals transmit, and $u(t)\ge 0$ tests per day are spread over the *testable population*

$$
x_T(t) = x_I(t) + (1-\theta)\bigl(x_S(t) + x_U(t)\bigr),
$$

where $\theta\in[0,1]$ is the testing specificity parameter (each test detects an infected person with probability $x_I/x_T$). The dynamics are

$$
\begin{aligned}
\dot x_S &= -\beta x_S \frac{x_I}{N}, &
\dot x_I &= \beta x_S \frac{x_I}{N} - u\frac{x_I}{x_T} - \gamma x_I, &
\dot x_D &= u\frac{x_I}{x_T} - \rho x_D, \\
\dot x_U &= \gamma x_I, &
\dot x_R &= \rho x_D, & &
\end{aligned}
$$

with infection rate $\beta(t)\ge 0$, recovery rate $\gamma>0$ and removal rate $\rho>0$. The infection rate $\beta$ and the testing specificity $\theta$ are piecewise constant in time, each constant on the intervals $[t_k, t_{k+1})$ of a partition of the time axis. The effective reproduction number is $R(t) = \dfrac{\beta(t)}{u(t)/x_T(t) + \gamma}\dfrac{x_S(t)}{N}$, and $\dot x_I = \bigl(\beta x_S/N - u/x_T - \gamma\bigr)x_I$.

**Proposition (BEST policy).** Let

$$
c^*(t) = x_T(t)\left[\frac{\beta(t)}{N}x_S(t) - \gamma\right]_+ ,
$$

where $[z]_+ = \max\{z,0\}$. Suppose that on an interval $[t^*,t_1)$ the infection rate $\beta$ is non-increasing and the testing specificity $\theta$ is non-decreasing, and that $x_I(t^*) > 0$. Then the constant testing rate $u(t) = c^*(t^*)$ for $t\in[t^*,t_1)$ is the best-effort testing rate at $t^*$: the smallest constant testing rate from $t^*$ onward that switches the epidemic from spreading ($x_I$ increasing) to non-spreading ($x_I$ not increasing) at $t^*$. Any $u\ge c^*(t^*)$ on $[t^*,t_1)$ makes $x_I$ non-increasing there, and decreasing if $u > c^*(t^*)$.

## Remarks

The sources' version: "Assume that the infection rate $\beta$ is non-increasing while the testing specificity parameter $\theta$ is non-decreasing on a time interval $[t^{*},t_{1})$, for some $t^{*}<t_{1}$. Then, the BEST policy at time $t^{*}$ is given by $u(t)=c^{*}(t^{*})=x_{\mathtt{T}}(t^{*})\left|\frac{\beta(t^{*})}{N}x_{\mathtt{S}}(t^{*})-\gamma\right|_{+},\ \forall t\in[t^{*},t_{1})$" (arXiv:2109.12553, Proposition 3; arXiv:2010.15438, Proposition 1, which has "the best effort strategy for testing (BEST)" for "the BEST policy"). The BEST policy at $t^*$ is "the minimum number of tests to be performed per day from time $t^{*}$ onward such that the epidemic switches from spreading to non-spreading at $t^{*}$", the epidemic being spreading if "$x_{\mathtt{I}}(t)$ is increasing" and non-spreading if "$x_{\mathtt{I}}(t)$ is not increasing" (arXiv:2109.12553, Section III). Their proofs show (proof of Proposition 3, (ii); proof of Proposition 1, (ii)) that "If $u(t)>c^{*}(t^{*})$ (resp., $u(t)\geq c^{*}(t^{*})$) for any $t\in[t^{*},t_{1})$, then $x_{\mathtt{I}}$ is decreasing (resp., non-increasing) on $[t^{*},t_{1})$".

The sources state no condition on $x_I(t^*)$, but presuppose that it is positive: "We remark that the BEST policy is meaningful only when the epidemic is spreading" (arXiv:2109.12553, Section III). The hypothesis $x_I(t^*) > 0$ states that presupposition.

Both proofs end: "If $u(t)<c^{*}(t^{*})$, for $t\in[t^{*},t_{1})$, then one can show that the epidemic goes on spreading in the interval $[t^{*},t_{1})$. Hence, $u(t)=c^{*}(t^{*})$ is the BEST policy at $t^{*}$" (arXiv:2109.12553, proof of Proposition 3; arXiv:2010.15438, proof of Proposition 1, which has "one can show easily"). This fails, see the Expansion.

The sources take the infection rate and the testing specificity piecewise constant: "Depending on the time periods when different NPI policies are implemented, we assume $\beta$ to be piece-wise constant", and "we consider $\theta=\theta(t)$ to be time-varying and piece-wise constant" (arXiv:2109.12553, Section II-A).

## Expansion

If $u(t)>c^*(t)$, the per-capita growth rate of $x_I$ is negative, so $x_I$ decreases. To get the same conclusion from the *constant* rate $c^*(t^*)$, note that while $x_I$ decreases and $\theta$ does not decrease, $x_T$ decreases. Since $x_S$ always decreases and $\beta$ does not increase, $c^*(t)$ decreases too. Hence $c^*(t^*)>c^*(t)$ persists on a maximal interval, and a continuation argument extends it to all of $[t^*,t_1)$. Because $c^*$ scales with $x_T$ and with the excess growth rate, the required testing rate rises steeply when testing starts late. The monotonicity hypotheses are essential: an increase in $\beta$ (for example, lifting a lockdown) or a fall in $\theta$ (less targeted testing) can make the frozen rate insufficient.

Derived here, not stated in the sources: $c^*(t^*)$ is the smallest constant rate that switches the epidemic at $t^*$. That it switches it is the proofs' statement above. Conversely, as $\beta$ is constant on some $[t^*, t^*+\delta)$, equal there to the value $\beta(t^*)$ used in $c^*(t^*)$, a constant rate $v$ with $0 \le v < c^*(t^*)$ gives $\dot x_I(t^*) = \big(\beta(t^*)x_S(t^*)/N - v/x_T(t^*) - \gamma\big)x_I(t^*) > 0$, because $x_I(t^*) > 0$ and $v < c^*(t^*) = x_T(t^*)\big(\beta(t^*)x_S(t^*)/N - \gamma\big)$; by continuity of $x_S$, $x_I$ and $x_T$, $\dot x_I > 0$ on some $[t^*, t^*+\eta)$, so the epidemic is still spreading right after $t^*$. Without $x_I(t^*) > 0$ the strict conclusion fails: if $x_I(t^*) = 0$, then $x_I$ stays $0$, which is non-increasing but not decreasing.

Derived here, not stated in the sources: the closing sentence of the sources' proofs is false in their own setting, where a rate below $c^*(t^*)$ need not keep the epidemic spreading on the whole interval. Take $\theta$ constant with $\theta < 1$, $\beta = \beta_0$ on $[t^*, t^*+\varepsilon)$ and $\beta = 0$ on $[t^*+\varepsilon, t_1)$, with $\beta_0 x_S(t^*)/N > \gamma$, so that $c^*(t^*) > 0$, and a constant rate $v$ with $0 < v < c^*(t^*)$. Then $\beta$ is piecewise constant and non-increasing, and on $[t^*+\varepsilon, t_1)$, $\dot x_I = -(v/x_T + \gamma)x_I < 0$, so $x_I$ decreases there: the epidemic does not go on spreading in $[t^*, t_1)$, although, by the previous paragraph, it is still spreading right after $t^*$, so that $v$ does not switch it at $t^*$.

Derived here, not stated in the sources: the minimality needs $\beta$ to take the value $\beta(t^*)$ right after $t^*$, which is why the Model takes its pieces closed on the left. If instead $\beta(t^*) = \beta_0$ with $\beta_0 x_S(t^*)/N > \gamma$ but $\beta = \beta_1$ on $(t^*, t_1)$ with $\beta_1 x_S(t^*)/N < \gamma$, then $\beta$ is non-increasing and $c^*(t^*) > 0$, but already $u = 0$ gives $\dot x_I = (\beta_1 x_S/N - \gamma)x_I < 0$ on $(t^*, t_1)$, as $x_S$ does not increase, so $x_I$ is decreasing on $[t^*, t_1)$ and $c^*(t^*)$ is not the smallest rate that stops its growth.

## Sources

- Muhammad Umar B. Niazi, Alain Kibangou, Carlos Canudas-de-Wit, Denis Nikitin, Liudmila Tumash, Pierre-Alexandre Bliman, "Effective Testing Policies for Controlling an Epidemic Outbreak", in 2021 60th IEEE Conference on Decision and Control (CDC) (2021), 2806–2811, <https://doi.org/10.1109/cdc45484.2021.9683300>. Published version of arXiv:2109.12553v1, cited next; locators and quotations are those of the arXiv version, the version read.
- Muhammad Umar B. Niazi, Alain Kibangou, Carlos Canudas-de-Wit, Denis Nikitin, Liudmila Tumash, Pierre-Alexandre Bliman, "Effective Testing Policies for Controlling an Epidemic Outbreak", arXiv:2109.12553v1 (2021): Section II-A (SIDUR model, Assumption 1, piecewise constant infection rate and testing specificity), Section III (the BEST policy), Proposition 3 with its proof. <https://arxiv.org/abs/2109.12553v1>
- Muhammad Umar B. Niazi, Alain Kibangou, Carlos Canudas-de-Wit, Denis Nikitin, Liudmila Tumash, Pierre-Alexandre Bliman, "Modeling and control of epidemics through testing policies", Annual Reviews in Control 52 (2021), 554–572, <https://doi.org/10.1016/j.arcontrol.2021.09.004>. Published version of arXiv:2010.15438v2, cited next; locators and quotations are those of the arXiv version, the version read.
- Muhammad Umar B. Niazi, Alain Kibangou, Carlos Canudas-de-Wit, Denis Nikitin, Liudmila Tumash, Pierre-Alexandre Bliman, "Modeling and Control of Epidemics through Testing Policies", arXiv:2010.15438v2 (2021), Section 2 (SIDUR model, testable population, reproduction numbers), Section 5.1 (Definition 1, Proposition 1 with its proof), Lemma 6. <https://arxiv.org/abs/2010.15438v2>
