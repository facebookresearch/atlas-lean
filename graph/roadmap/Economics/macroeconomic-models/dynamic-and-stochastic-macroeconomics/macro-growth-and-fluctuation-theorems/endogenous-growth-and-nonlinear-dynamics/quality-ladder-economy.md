# Quality-ladder creative-destruction economy

In a quality-ladder economy, every product line climbs a ladder of discrete quality steps; innovations arrive at Poisson rates driven by research, raise quality by a fixed factor, and transfer the monopoly to the innovator, destroying the incumbent's rents.

**Setting.** Time is continuous. There is a set of product lines $j\in J$, either a single line or the unit interval $J=[0,1]$, a fixed quality step $\gamma>1$, and an interest rate path $r_t>0$.

**Definition (Quality-ladder economy).** Line $j$ carries a quality level $q_{j,t}=\gamma^{k_{j,t}}q_{j,0}$, where $k_{j,t}\in\{0,1,2,\dots\}$ counts innovations in line $j$ up to date $t$. Innovations in line $j$ arrive as a Poisson process with intensity $\iota_{j,t}\ge0$, an increasing function of research effort in that line (for instance $\iota=\lambda n$ for research labor $n$ and productivity $\lambda>0$). At each arrival the quality rises from $q$ to $\gamma q$ and the innovator becomes the sole producer of the line, replacing the incumbent. If $\pi_t$ is the flow profit of the current leader, the value $V_t$ of a leadership position satisfies

$$
r_tV_t=\pi_t+\dot V_t-\iota_tV_t.
$$

Free entry into research requires the expected gain from research effort to equal its cost whenever effort is positive. A stationary research equilibrium is an equilibrium in which research effort, the quality-adjusted wage and quality-adjusted profits are constant over time.

**Conventions.** The innovation counts in different lines are independent given effort. Aggregate productivity is $\exp\int_J\log q_{j,t}\,dj$ on a continuum, where all qualities are positive and $j\mapsto\log q_{j,t}$ is integrable, or $q_t$ itself with one line.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Aghion and Howitt, A model of growth through creative destruction, Econometrica 60 (1992)](https://doi.org/10.2307/2951599)
- [Grossman and Helpman, Quality ladders in the theory of growth, Review of Economic Studies 58 (1991)](https://ideas.repec.org/a/oup/restud/v58y1991i1p43-61..html)
