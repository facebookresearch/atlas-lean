# Growth factor with production taxes and search subsidies

In the [imitation economy](imitation-economy-with-heterogeneous-firms.md), let a producing firm pay a constant proportional tax
$\tau \in [0, 1)$ on output and a searching (imitating) firm with productivity $z$ receive a constant subsidy $\varsigma z$, $0 \le \varsigma < 1 - \tau$, so that

$$V_t(z) = \max\Bigl\{(1 - \tau)z + \tfrac{1}{1 + r}V_{t+1}(z),\ \varsigma z + \tfrac{1}{1 + r}\int V_{t+1}(z')\,dF_t(z' \mid z' \ge m_{t+1})\Bigr\}$$

with a constant interest rate $r > 0$. Suppose $f_t(z) = \alpha m_t^\alpha z^{-\alpha - 1}$ on $[m_t, \infty)$ with $\alpha > 1$ (a Pareto distribution, as the
truncation law of motion produces from a Pareto $F_0$), that $m_{t+1} = g m_t$ with a constant $g$, that firms with $z < g m_t$ search and those above
produce (the threshold firm is indifferent), and that the value of a searching firm is $V_t(z) = m_t W + \varsigma z$ on $[m_t, g m_t]$ for a constant $W$,
with $g < 1 + r$. Write

$$A = \frac{1}{1 + r}\,\frac{\alpha}{\alpha - 1}.$$

Then

$$W = \frac{\bigl(1 - \tau - \tfrac{r}{1 + r}\varsigma\bigr)\,g}{1 - g/(1 + r)}\qquad\text{and}\qquad g^{\alpha - 1}\Bigl[(1 - \tau) - \varsigma\Bigl(\frac{r}{1 + r} + A\Bigr)\Bigr] = (1 - \tau - \varsigma)\,A ,$$

so, when the bracket is positive,

$$g = \Bigl(\frac{(1 - \tau - \varsigma)\,A}{(1 - \tau) - \varsigma\bigl(r/(1 + r) + A\bigr)}\Bigr)^{1/(\alpha - 1)} .$$

With $\tau = \varsigma = 0$ and $1/(1 + r) = \beta g^{-\gamma}$ this gives $g^{\alpha - 1 + \gamma} = \beta\alpha/(\alpha - 1)$, the growth factor of
[balanced growth with a Pareto productivity distribution](balanced-growth-with-pareto-productivity.md).

*Proof.* At the threshold $g m_t$ the firm is indifferent: producing gives $(1 - \tau)gm_t + V_{t+1}(gm_t)/(1 + r)$, and $gm_t$ lies in the search
region of $t + 1$, so $V_{t+1}(gm_t) = gm_tW + \varsigma gm_t$. Equating with the searching value $m_tW + \varsigma gm_t$ gives

$$m_tW = (1 - \tau - \varsigma)gm_t + \frac{gm_tW + \varsigma gm_t}{1 + r};$$

dividing by $m_t$ and solving gives the formula for $W$ (here $g < 1 + r$ is used).
Equating the producing value at $gm_t$ with the value of searching there,

$$\varsigma gm_t + \frac{1}{1 + r}\alpha(gm_t)^\alpha\int_{gm_t}^\infty V_{t+1}(z')z'^{-\alpha - 1}dz',$$

and splitting the integral at $g^2m_t$ (below it a firm searches at $t + 1$ with value $gm_tW + \varsigma z'$; above it the firm produces, and its
continuation is evaluated by the same indifference condition one period later), the equation divided by $gm_t$ is

$$\begin{aligned}1 - \tau - \frac{r\varsigma}{1 + r} + \frac{W}{1 + r} &= \frac{\alpha}{1 + r}\Bigl[\frac{\varsigma(1 - g^{1 - \alpha})}{\alpha - 1} + \frac{W(1 - g^{-\alpha})}{\alpha}\Bigr] + A(1 - \tau)g^{1 - \alpha}\\ &\quad + \frac{g^{1 - \alpha}}{1 + r}\Bigl(1 - \tau - \frac{r\varsigma}{1 + r} + \frac{W}{1 + r}\Bigr).\end{aligned}$$

Multiplying by $g^\alpha(1 + r)$ and substituting $W$ leaves

$$\Bigl[(1 - \tau)(1 + r) - \varsigma\Bigl(r + \frac{\alpha}{\alpha - 1}\Bigr)\Bigr]g^\alpha = g\,\frac{\alpha}{\alpha - 1}(1 - \tau - \varsigma),$$

which is the stated equation after dividing by $g(1 + r)$. $m_t$ drops out at every step, so constant $W$ and $g$ are consistent with the
assumed forms. $\square$

The page follows the source's derivation (its Appendix D), which shows that the assumed forms are consistent and determines $W$ and $g$; like the
source, it does not prove that this is the only equilibrium of the tax economy. The source writes the result as equation (24) and omits its proof in
the main text.

## Depends on

- [Imitation economy with heterogeneous firms](imitation-economy-with-heterogeneous-firms.md)

## Proof depends on

None.

## Informally uses

- [Balanced growth with a Pareto productivity distribution](balanced-growth-with-pareto-productivity.md): the case $\tau = \varsigma = 0$.

## Sources

- J. Perla and C. Tonetti, "Equilibrium imitation and growth", *Journal of Political Economy* 122(1):52–76, 2014, <https://doi.org/10.1086/674362>:
    - Section IV.A, the firm problem (23) and the growth factor (24) (copy pp.19–20);
    - online Appendix D, equations (D1)–(D21) (copy pp.26–29).
