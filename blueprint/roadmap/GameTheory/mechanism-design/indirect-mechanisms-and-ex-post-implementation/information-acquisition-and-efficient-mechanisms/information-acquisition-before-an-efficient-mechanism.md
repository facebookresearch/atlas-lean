# Information acquisition before an efficient mechanism

Agents $i = 1, \dots, I$ have quasilinear utilities $u_i(x, \theta)$ over allocations $x$ in a set $X$ and states $\theta = (\theta_1, \dots, \theta_I)$, whose components are independent under the prior; values are *private* if $u_i$ depends on $\theta$ only through $\theta_i$. Before a mechanism is run, each agent $i$ chooses an experiment $\alpha_i$ from a compact interval $A_i$, a joint distribution of a signal $s_i$ and $\theta_i$, at cost $c_i(\alpha_i)$, and forms the posterior $p_i(\theta_i \mid s_i, \alpha_i)$. With $u(x, \theta) = \sum_i u_i(x, \theta)$, the ex post efficient allocation $x(p)$ maximizes expected social utility given the posteriors, and an experiment profile $\alpha$ is a *local social optimum* if for every $i$, $\alpha_i$ maximizes

$$
\int u(x(p), p)\, dF^{(\alpha_i', \alpha_{-i})}(p) - c_i(\alpha_i')
$$

over $\alpha_i' \in A_i$, where $F^\alpha$ is the induced distribution of posteriors. A *VCG mechanism* implements $x(p)$ with transfers $t_i(p) = h_i(p_{-i}) - u_{-i}(x(p), p_{-i})$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Dirk Bergemann and Juuso Välimäki, "Information Acquisition and Efficient Mechanism Design", Econometrica 70(3) (2002), 1007–1033, doi:10.1111/1468-0262.00317, Section 2 and Section 4, Definitions 1–2 and equation (10) (pp. 1009–1012, 1018).
