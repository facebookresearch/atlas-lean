# Outside economic environments no costless extension satisfies no veto power

In the [environment with evidence](../implementation-with-evidence/mechanisms-with-evidence-and-nash-implementation.md), suppose the environment is not economic: at some state $\theta$ some outcome-evidence profile $(a, e)$ is top-ranked by a set $J$ of $n - 1$ players. If the remaining player $k \notin J$ has some evidence that is costly at $\theta$ given $a$, that is $E^\ell_k(\theta, a) \neq E_k$, then no [costless extension](extended-outcome-spaces-and-costless-extensions.md) of any social choice function satisfies standard no veto power on the extended outcome space.

## Proof sketch

The players in $J$ top-rank $(a, e_J, e'_k)$ for every $e'_k \in E_k$, because their payoffs do not depend on $k$'s evidence. Standard no veto power would put $(a, e_J, e'_k)$ in $\hat f(\theta)$ for $e'_k \notin E^\ell_k(\theta, a)$; if $a \neq f(\theta)$ this contradicts $\hat f$ being an extension, and if $a = f(\theta)$ it contradicts costlessness.

## Depends on

- [Extended outcome spaces and costless extensions](extended-outcome-spaces-and-costless-extensions.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 4, footnote 24 (p. 341).
