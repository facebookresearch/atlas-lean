# Kim efficiency of information systems in agency

In moral-hazard problems solved by the first-order approach, an information system implements any action more cheaply if its likelihood-ratio distribution is a mean-preserving spread of the other's, a criterion weaker than Blackwell dominance.

**Setting.** An agent with utility $u(w)-c(a)$, $u$ strictly increasing and strictly concave, chooses effort $a$ in an interval; the principal observes a signal with positive density $f(x\mid a)$ on a common support. Assume differentiation in $a$ can be interchanged with integration for normalization, expected utility and any garbling used in the comparison, the score is integrable, and the first-order approach is valid for the target action. For an information system and target action $a$, let

$$
\ell(x)=\frac{f_a(x\mid a)}{f(x\mid a)},
$$

whose distribution under $f(\cdot\mid a)$ has mean $0$.

**Theorem (Kim 1995).** If the distribution of $\ell$ under system $P$ is a mean-preserving spread of its distribution under system $Q$, then the minimum expected cost of implementing $a$ under $P$ is at most that under $Q$. If $P$ is Blackwell more informative than $Q$, the spread condition holds, but not conversely.

## Expansion

- Under the first-order approach the optimal wage depends on $x$ only through $\ell(x)$, via the Mirrlees–Holmström condition $1/u'(w)=\lambda+\nu\ell$.
- Recast the cost-minimization as a problem over distributions of $\ell$ with mean $0$, and show its value is decreasing in the convex order.
- Blackwell garbling makes $\ell_Q$ a conditional expectation of $\ell_P$, which gives the spread.

## Depends on

- [Monotone decision problem](monotone-decision-problem.md)

## Proof depends on

- [Monotone decision problem](monotone-decision-problem.md)

## Sources

- [Kim, S. K. (1995). Efficiency of an Information System in an Agency Model. Econometrica 63, 89–102](https://doi.org/10.2307/2951698)
