
# Static search equilibrium with recruiting costs

A unit labor force is matched to firms by a constant-returns matching function. With tightness $\theta$, the job-finding probability is $f(\theta)$ and the vacancy-filling probability is $q(\theta) = f(\theta)/\theta$. Assume $f$ is continuously differentiable on $[0, \infty)$ with $f' > 0$, with $f(0) = 0$ and $f(\theta) \to 1$ as $\theta \to \infty$, and $q$ is continuously differentiable, positive and nonincreasing on $(0, \infty)$. Jobs are destroyed with probability $s \in (0, 1)$ each period, and the discount factor is $\delta \in (0, 1)$. In a steady state, employment and tightness lie on the *Beveridge curve*

$$N(\theta) = \frac{1}{(1 - s) + s/f(\theta)},$$

which increases continuously from $0$ to $1$. A vacancy costs $c\, a$ per period, where $a > 0$ is technology and $c > 0$ the recruiting cost. Write $\kappa = 1 - \delta (1 - s) \in (0, 1)$.

In a static environment, the firms' first-order condition takes the following forms, each paired with the Beveridge curve, in four models:

- *MP* (output $aN$, Nash wages with worker share $\beta \in (0, 1)$):

    $$1 - \beta = c \Bigl( \frac{\kappa}{q(\theta)} + \delta (1 - s)\, \beta\, \theta \Bigr);$$

- *SZ* (output $a N^\alpha$ with $\alpha \in (0, 1)$, Stole–Zwiebel wages):

    $$\frac{1 - \beta}{1 - \beta (1 - \alpha)}\, \alpha N^{\alpha - 1} = c \Bigl( \frac{\kappa}{q(\theta)} + \delta (1 - s)\, \beta\, \theta \Bigr);$$

- *MPR* (output $aN$, rigid wage $w_0 a^\gamma$ with $w_0 > 0$ and $\gamma \in [0, 1)$):

    $$1 - w_0 a^{\gamma - 1} = \frac{c \kappa}{q(\theta)};$$

- *rationing model* (output $a N^\alpha$ with $\alpha \in (0, 1)$, rigid wage $w_0 a^\gamma$):

    $$\alpha N^{\alpha - 1} - w_0 a^{\gamma - 1} = \frac{c \kappa}{q(\theta)}.$$

*Unemployment* is $U = 1 - (1 - s) N$, the number of workers who look for a job at the start of a period. Jobs are *rationed* at technology $a$ if the limit of equilibrium employment as $c \to 0$ is below $1$. *Rationing unemployment* is $1$ minus that limit, and *frictional unemployment* is unemployment minus rationing unemployment.

## Depends on

None: the definition is stated directly in terms of real functions and equations; it uses no other page of the graph.

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- P. Michaillat, "Do matching frictions explain unemployment? Not in bad times", *American Economic Review* 102(4):1721–1750, 2012, <https://doi.org/10.1257/aer.102.4.1721> (version read: the published article on the author's site, <https://pascalmichaillat.org/1.pdf>, with its online appendix, <https://pascalmichaillat.org/1a.pdf>): Section I (unemployment at the start of a period (1), the Beveridge curve (3) and the firm's first-order condition (7)), Section II (Assumptions 1–5 and the equilibrium conditions (10), (12) and (13)) and Section III (condition (14), and rationing and frictional unemployment (15) and (16)). This page states the static equilibrium conditions directly; the source derives them from the Euler equation (7), normalizing by technology.
