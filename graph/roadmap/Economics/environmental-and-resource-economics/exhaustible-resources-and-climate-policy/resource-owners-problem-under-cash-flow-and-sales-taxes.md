# Resource owner's problem under cash flow and sales taxes

A competitive owner of a carbon stock takes the consumer price path $P$ as given, with no sign or regularity assumption on $P:\mathbb R\to\mathbb R$. Write $S_0$ for the initial stock and $g(s)$ for the cost per unit extracted at stock $s$. The function $g$ is differentiable on $\mathbb R$ with $g'(s)<0$ everywhere. The interest rate is $i$ and the constant expropriation hazard is $\pi\ge 0$.

A sales tax at constant rate $\tau$ leaves the fraction $\theta=1-\tau\in(0,1]$ of the price. The cash flow tax leaves a factor $\theta^\ast(t)=a e^{bt}$, where $a=\theta^\ast(0)>0$ and $b=\hat\theta^\ast<i+\pi$. Thus the effective discount rate is $d=i+\pi-b>0$.

An extraction plan consists of real-valued extraction and stock paths $R,S:\mathbb R\to\mathbb R$, subject to the following conditions:

- $S(0)=S_0$, and for every $t\ge 0$ one has $R(t)\ge 0$ and $\dot S(t)=-R(t)$, with a right derivative at zero. There is no separate sign constraint on $S_0$ or $S(t)$.
- The discounted cash flow in the following integral is Lebesgue integrable on $(0,\infty)$. The plan's present value is

    $$
    V(R,S)=\int_0^\infty a\big(\theta P(u)R(u)-g(S(u))R(u)\big)e^{-du}\,du.
    $$

The owner's problem is to maximize $V$. A pair $(R,S)$ is **optimal** if and only if it is an extraction plan and $V(\widetilde R,\widetilde S)\le V(R,S)$ for every extraction plan $(\widetilde R,\widetilde S)$ with the same model parameters. This definition does not assert existence or uniqueness.

## Remarks

The source's claims beyond the statement above.

Sinn's model is described as giving a survival probability $e^{-\pi t}$ at time $t\ge 0$, allowing a sales tax factor that varies with time and aggregate extraction, and specifying a lower bound $b>c$ for some $c<0$ (§§3.3, 5 and Appendix, (A.1)) (not read; unverified).

For a constant sales tax factor, Sinn's current-value Hamiltonian with shadow price $\lambda$ is reported as (Appendix, (A.2)) (not read; unverified)

$$
H=a\big(\theta P R-g(S)R\big)-\lambda R.
$$

The **stationarity system** attributed to Sinn for $(R,S,\lambda)$ consists of the stationarity condition and the canonical equation at each time under consideration (Appendix, (A.3)–(A.4)) (not read; unverified):

$$
\lambda=a\big(\theta P-g(S)\big),\qquad \dot\lambda=d\lambda+a g'(S)R.
$$

Sinn is reported to claim that these equations, together with the transversality condition

$$
\lim_{t\to\infty} a S(t)\lambda(t)e^{-dt}=0,
$$

are necessary for optimality (Appendix, (A.2)–(A.5)) (not read; unverified). They are not imposed in the definition of an optimal plan.

## Sources

- ATLAS, *Resource owner's problem under cash flow and sales taxes* (revision `915ba62653a1`, opening two paragraphs and the displays for the objective, stationarity system and transversality condition).
- H.-W. Sinn, *Public policies against global warming: a supply side approach*, International Tax and Public Finance 15(4), 360–394 (2008), §§3.1, 3.3, 5 (13)–(15) and Appendix (A.1)–(A.5) (not read; unverified).
