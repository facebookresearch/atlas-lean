# Basic reproductive ratio with gamma-distributed maturation

Consider a within-host model with healthy target cells $x$, produced at rate $\lambda$ and dying at
per capita rate $d_x$; immature infected cells $w_1, \dots, w_n$, each stage progressing to the
next at per capita rate $m_n$ and dying at per capita rate $d_w$; and mature infected cells $y$,
which infect target cells at rate $\beta x y$ and die at per capita rate $d_y$. Each infection
transfers one target cell to the first immature stage. Take $n \ge 1$, $d_x,d_y,m>0$,
$\lambda,\beta,d_w\ge 0$ and $m_n=nm$, with $\beta$ constant.

The time to maturity before accounting for deaths is the sum of $n$ independent exponential
waiting times of rate $m_n$. It has the Erlang density on $\tau \ge 0$

$$p(\tau) = \frac{m_n^{\,n}\, \tau^{\,n-1} e^{-m_n \tau}}{(n-1)!},$$

with mean $1/m$ independently of $n$ and standard deviation $1/(m\sqrt{n})$. The basic
reproductive ratio is the expected number of new infections caused by one newly infected cell
at the infection-free target level $\lambda/d_x$. For maturation law $\mu$ this count is

$$R_0(\mu) = \int e^{-d_w \tau}\,\beta\frac{\lambda}{d_x}\,\frac{1}{d_y}\,d\mu(\tau).$$

For the Erlang law it is

$$R_0 = \frac{\lambda \beta}{d_x d_y} \Bigl(\frac{n m}{n m + d_w}\Bigr)^{\! n}.$$

As $n \to \infty$, the probability of deviating from $1/m$ by at least $\varepsilon$ tends to
zero for every $\varepsilon>0$, and the ratios converge to the value for the constant delay
$\tau=1/m$:

$$R_0 = \frac{\lambda \beta}{d_x d_y}\, e^{-d_w / m}.$$

For the fixed delay, the immature stages are replaced by an influx into $y$ of
$\beta x(t-\tau)y(t-\tau)e^{-d_w\tau}$. In both models at constant drug levels, consider
continuous nonnegative solutions for $t\ge 0$, with continuous nonnegative history on
$[-\tau,0]$ in the delay model. If $R_0>1$ and an infected population is nonzero at some
$t\ge 0$, the infection persists: the solution tends to an equilibrium with $y>0$.
If $R_0<1$, all infected populations tend to zero.

## Sources

- I. A. Neagu, J. Olejarz, M. Freeman, D. I. S. Rosenbloom, M. A. Nowak, A. L. Hill,
  "Life cycle synchronization is a viral drug resistance mechanism",
  PLoS Computational Biology 14 (2018) e1005947, Eqs. (2), (4) and (5),
  <https://doi.org/10.1371/journal.pcbi.1005947> (PMC5813899).
