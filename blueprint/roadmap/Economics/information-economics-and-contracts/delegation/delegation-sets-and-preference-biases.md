# Delegation sets, backward bias and forward bias

A principal and an agent must take a decision $y$ in a large compact interval $Y = [y_{\mathrm{Lower}}, y_{\mathrm{Upper}}] \subset \mathbb{R}$, with $y_{\mathrm{Lower}} \le y_{\mathrm{Upper}}$, containing both $y_P([0,1])$ and $y_A([0,1])$. The agent observes the state $\theta \in [0, 1]$; the principal holds a probability prior $\mu$ with distribution $F(\theta)=\mu(({-\infty},\theta])$ and a density $f$ that is absolutely continuous on $[0,1]$ and strictly positive at every state in $[0,1]$, where $\mu=(\operatorname{Lebesgue}|_{[0,1]})f$. Contingent transfers are impossible and the agent's participation is assured. After the source's normalization the principal's utility is $u_P(y, \theta) = -(y - y_P(\theta))^2$ with $y_P$ continuous on $[0,1]$, and the agent's is $v_A(y - y_A(\theta), \theta)$, where for each $\theta\in[0,1]$, $v_A(\cdot, \theta)$ is single peaked and symmetric around $0$, with $v_A(-t,\theta)=v_A(t,\theta)$ for every real $t$ and strictly decreasing as $t$ increases in $[0,\infty)$, and the agent's preferred decision is $y_A(\theta) = \alpha + \beta\theta$ with $\beta > 0$.

The principal chooses a _delegation set_: a nonempty compact set $D \subseteq Y$ from which the agent, knowing $\theta$, picks a decision he likes best. An admissible response is a measurable function $g:\mathbb{R}\to\mathbb{R}$ with integrable principal utility, such that for every $\theta\in[0,1]$, $g(\theta)\in D$ maximizes $v_A(y-y_A(\theta),\theta)$ over $y\in D$; any such maximizing selection is allowed at ties. Its expected principal utility is $\int u_P(g(\theta),\theta)\,d\mu(\theta)$. Without delegation the principal takes her best uninformed decision $y_P^*$, where the best uninformed decision is the minimizer of $\mathbb{E}[(y - y_P(\theta))^2]$ over $y\in Y$ (which lies in $Y$ since $Y$ is a large interval); its benchmark value is $\mathbb{E}[y_P(\theta)]$; _delegation is valuable_ if some delegation set with at least two distinct decisions and an admissible response gives her a strictly higher expected utility than the constant response $g(\theta)=y_P^*$.

For $\theta\in[0,1]$, two measures of preference divergence govern the solution: the _backward bias_

$$
T(\theta) = F(\theta)\bigl[y_A(\theta) - \mathbb{E}[y_P(z) \mid z \le \theta]\bigr]
$$

and the _forward bias_

$$
S(\theta) = \bigl(1 - F(\theta)\bigr)\bigl[y_A(\theta) - \mathbb{E}[y_P(z) \mid z \ge \theta]\bigr] .
$$

Conditional means are integrals against the normalized restriction $\mu(A)^{-1}\mu|_A$, with mean zero when the conditioning event $A$ has zero prior mass.

The principal and the agent are _minimally aligned_ if $T(\theta^*) > 0 > S(\theta^*)$ for some $\theta^* \in (0, 1)$; its conditional-mean criterion is

$$
\mathbb{E}[y_P \mid z \le \theta^*] < y_A(\theta^*) < \mathbb{E}[y_P \mid z \ge \theta^*].
$$

A delegation set is optimal if it has an admissible response whose expected principal utility is at least that of every admissible response to every delegation set. _Threshold delegation_ is optimal if an optimal delegation set is a single nondegenerate interval $[\underline y, \bar y]$ with $\underline y > \min y_A([0, 1])$ and $\bar y < \max y_A([0, 1])$, equivalently $\alpha<\underline y<\bar y<\alpha+\beta$.

## Expansion

Statement prerequisites:

None: the statement introduces every object it uses.

Proof prerequisites:

None: a definition has no proof.

## Sources

- R. Alonso and N. Matouschek, "Optimal delegation", *Review of Economic Studies* 75(1) (2008), 259–293, <https://doi.org/10.1111/j.1467-937x.2007.00471.x>: Section 3 (model, transformations, equations (1) and (2)), Section 4 (delegation sets), Section 5.1 (minimal alignment) and Section 6.3 (interval and threshold delegation). Read in the authors' accepted manuscript, identified as such by the repository cover sheet.
