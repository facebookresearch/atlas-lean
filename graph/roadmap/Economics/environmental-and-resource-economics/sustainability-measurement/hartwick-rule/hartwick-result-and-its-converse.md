# The Hartwick result and its converse

Consider the setting of [competitive paths and the Hartwick investment rule](competitive-paths-and-the-hartwick-investment-rule.md), with finite-dimensional, differentiable paths: constant population, time-independent technology, and a path that is competitive during $(0, T)$ at discount factors $\mu$ and prices $(p, q)$.

**Theorem.**

1. On $(0, T)$, $\mu(t)\, \partial u(c(t))/\partial c_i = p_i(t)$ whenever $c_i(t) > 0$, and $p(t)\dot c(t) + \frac{d}{dt}\big(q(t)\dot k(t)\big) = 0$.
2. *(Hartwick result.)* If the Hartwick investment rule is followed on $(0, T)$, utility is constant on $(0, T)$.
3. *(Generalized Hartwick result.)* If the generalized Hartwick investment rule is followed on $(0, T)$, utility is constant on $(0, T)$.
4. *(Converse of the generalized result.)* If utility is constant on $(0, T)$, the value of net investment $q(t)\dot k(t)$ is constant on $(0, T)$, so the generalized Hartwick investment rule is followed.

The converse of the ordinary Hartwick result fails: in the one-good Ramsey model with $c + \dot k \le f(k)$, $f' > 0$, $f'' < 0$, $f(0) = 0$ and Inada conditions, constant consumption on an interval is compatible with $q\dot k = \nu \ne 0$, for instance $\nu < 0$ with consumption above output for a while. Applied on the whole time axis, parts 2 and 3 give an egalitarian utility path.

*Proof sketch.* The first identity is the first-order condition of the utility condition. Because $F$ does not depend on time, the profit condition at $t$ evaluated at the triple attained at $t + \Delta$ gives a value no larger than at $\Delta = 0$; dividing by $\Delta$ and letting $\Delta \to 0$ from both sides gives $p \dot c + q \ddot k + \dot q \dot k = 0$. Then $\mu \dot u = p \dot c = -\frac{d}{dt}(q \dot k)$, which vanishes when $q\dot k$ is constant, and conversely.

## Depends on

- [Competitive paths and the Hartwick investment rule](competitive-paths-and-the-hartwick-investment-rule.md)

## Proof depends on

None.

## Sources

- G. B. Asheim, W. Buchholz and C. Withagen, "The Hartwick rule: myths and facts", *Environmental and Resource Economics* 25(2):129–150, 2003, <https://doi.org/10.1023/A:1023909217989>; this page follows the discussion paper (CentER Discussion Paper 2002-52, Tilburg University, 22 May 2002): Lemma 1, Propositions 1–3 with proofs, Incorrect Claim 1 with its Ramsey counterexample, Corollaries 1–2. Its correspondence with the published article has not been assessed.
