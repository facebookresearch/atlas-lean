# Extended outcome spaces and costless extensions

In the [environment with evidence](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md), the *extended outcome space* is $\hat A = A \times E$: a hypothetical planner who could choose evidence profiles, so that evidence is *alienable*. A correspondence $\hat f : \Theta \rightrightarrows \hat A$ is an *extension* of the social choice function $f$ if there is a correspondence $\hat e : \Theta \rightrightarrows E$ with $\hat f(\theta) = \{(f(\theta), e) : e \in \hat e(\theta)\}$ for every $\theta$, written $\hat f = (f, \hat e)$; it is a *costless extension* if moreover $\hat e(\theta) \subseteq E^\ell(\theta, f(\theta))$ for every $\theta$. An extension is *Maskin-monotonic on the extended outcome space* if for all $\theta$, $(a, e) \in \hat f(\theta)$ and $\theta'$,

$$\forall i, b, e'_i : \big[U_i(a, e_i, \theta) \ge U_i(b, e'_i, \theta) \implies U_i(a, e_i, \theta') \ge U_i(b, e'_i, \theta')\big]$$

implies $(a, e) \in \hat f(\theta')$. It satisfies *standard no veto power on the extended outcome space* if for every $\theta$, every $(a, e)$ such that $(a, e_i)$ maximizes $U_i(\cdot, \cdot, \theta)$ for at least $n - 1$ players $i$ belongs to $\hat f(\theta)$. A mechanism $(\hat M, \hat g)$ with $\hat g : \hat M \to \hat A$, in which player $i$'s payoff from $\hat g(\hat m) = (a, e)$ at $\theta$ is $U_i(a, e_i, \theta)$, *implements $\hat f$ with alienable evidence* if for every $\theta$ the set of its pure-strategy Nash equilibrium outcomes at $\theta$ equals $\hat f(\theta)$.

## Depends on

- [Mechanisms with evidence and Nash implementation](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 4 (p. 339), footnotes 19 and 21 (pp. 339–340).
