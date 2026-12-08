# No veto power with evidence

In the [environment with evidence](mechanisms-with-evidence-and-nash-implementation.md), a social choice function $f$ satisfies *no veto power* if for every state $\theta$ and every outcome-evidence profile $(a, e)$ such that

$$\big|\{i : (a, e_i) \in \arg\max_{a', e'_i} U_i(a', e'_i, \theta)\}\big| \ge n - 1,$$

we have $a = f(\theta)$. In an economic environment every social choice function satisfies it vacuously; with separable preferences it is Maskin's no veto power condition on outcomes.

## Depends on

- [Mechanisms with evidence and Nash implementation](mechanisms-with-evidence-and-nash-implementation.md)

## Proof depends on

None.

## Sources

- Navin Kartik and Olivier Tercieux, "Implementation with Evidence", Theoretical Economics 7(2) (2012), 323–355, doi:10.3982/TE723, Section 3, Definition 6 and the paragraph after it (p. 337).
