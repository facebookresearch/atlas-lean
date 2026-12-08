
# Two-rung job ladder with a choice of on-the-job search intensity

Time is continuous. A unit measure of risk-neutral workers discounting at rate $r > 0$ are unemployed (measure $u_t$), employed in a low-productivity job ($\gamma_t$) or employed in a high-productivity job ($\xi_t$), with $u_t + \gamma_t + \xi_t = 1$. Output in a job is $p y$ with aggregate productivity $p$ and match productivity $\underline y$ for jobs found from unemployment and $\bar y > \underline y$ for jobs found from a low-productivity job. Unemployed workers get flow utility $p b$. Workers in low-productivity jobs search passively at no cost with intensity $\lambda_0 > 0$, or actively at intensity $\lambda_0 + \lambda_1$ ($\lambda_1 > 0$) at flow cost $p k$; workers in high-productivity jobs do not search. Write $\omega_t \in \{0, 1\}$ for an individual's search choice, $\Omega_t \in \{0, 1\}$ for the aggregate one, and $\lambda(\Omega) = \lambda_0 + \Omega \lambda_1$.

A large measure of potential firms can open vacancies at flow cost $c$. A constant-returns matching function $m(v_t, s_t)$, strictly increasing and concave in each argument, meets vacancies $v_t$ with the effective measure of searchers $s_t(\Omega_t) = u_t + \lambda(\Omega_t)\gamma_t$; with tightness $\theta_t = v_t/s_t$ an unemployed worker finds a job at rate $m(\theta_t)$, a low-productivity worker at rate $\lambda(\omega_t)\, m(\theta_t)$, and a vacancy is filled at rate $q(\theta_t) = m(\theta_t)/\theta_t$. Jobs end at rate $\delta > 0$. Search intensity is private information.

The values of an unemployed worker $U_t$, of a worker in a low and in a high job $\underline E_t, \bar E_t$, of a vacancy $V_t$ and of filled low and high jobs $\underline J_t, \bar J_t$ satisfy

$$rU_t = pb + m(\theta_t)(\underline E_t - U_t) + \dot U_t, \qquad r\bar E_t = \bar w_t - \delta(\bar E_t - U_t) + \dot{\bar E}_t,$$

$$r\underline E_t = \underline w_t - \omega_t p k + \lambda(\omega_t)\, m(\theta_t)(\bar E_t - \underline E_t) - \delta(\underline E_t - U_t) + \dot{\underline E}_t,$$

$$rV_t = -c + q(\theta_t)\Bigl[\frac{u_t}{s_t}\underline J_t + \frac{\lambda(\Omega_t)\gamma_t}{s_t}\bar J_t - V_t\Bigr] + \dot V_t,$$

$$r\underline J_t = p\underline y - \underline w_t - [\lambda(\Omega_t)m(\theta_t) + \delta](\underline J_t - V_t) + \dot{\underline J}_t, \qquad r\bar J_t = p\bar y - \bar w_t - \delta(\bar J_t - V_t) + \dot{\bar J}_t.$$

Wages are those of sequential auctions with offer matching, which the source's equilibrium definition fixes as

$$\underline w_t = p\Bigl[b\,\frac{r + \lambda(\Omega_t)m(\theta_t) + \delta}{r + \delta} - \frac{\lambda(\Omega_t)m(\theta_t)}{r + \delta}\,\underline y + \Omega_t k\Bigr], \qquad \bar w_t = p\underline y,$$

and the stocks evolve by

$$\dot\gamma_t = u_t m(\theta_t) - \gamma_t[\delta + \lambda(\Omega_t)m(\theta_t)]$$

and $\dot\xi_t = \gamma_t\lambda(\Omega_t)m(\theta_t) - \delta\xi_t$.

## Expansion

Statement prerequisites:

None: the definition is stated directly in terms of real numbers, functions, sets and measures; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- J. Eeckhout and I. Lindenlaub, "Unemployment cycles", *American Economic Journal: Macroeconomics* 11(4):175–234, 2019, <https://doi.org/10.1257/mac.20180105>: Section I (agents and technology, market frictions and search, the Bellman equations (1)–(6), wage setting (7)–(8) and the laws of motion (9)–(11)).
