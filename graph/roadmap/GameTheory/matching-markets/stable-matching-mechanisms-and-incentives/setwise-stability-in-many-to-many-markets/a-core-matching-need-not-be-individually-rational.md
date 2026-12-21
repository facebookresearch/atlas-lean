# A core matching need not be individually rational

Consider the [finite many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md) with workers $w_1, w_2, w_3$ and firms $f_1, f_2, f_3$, in which each agent ranks the following sets from best to worst and finds every other set worse than $\emptyset$:

| agent | ranking |
|---|---|
| $w_1$ | $\{f_3\}, \{f_2, f_3\}, \{f_1, f_3\}, \{f_1\}, \{f_2\}$ |
| $w_2$ | $\{f_1\}, \{f_1, f_3\}, \{f_1, f_2\}, \{f_2\}, \{f_3\}$ |
| $w_3$ | $\{f_2\}, \{f_1, f_2\}, \{f_2, f_3\}, \{f_3\}, \{f_1\}$ |
| $f_1$ | $\{w_3\}, \{w_2, w_3\}, \{w_1, w_3\}, \{w_1\}, \{w_2\}$ |
| $f_2$ | $\{w_1\}, \{w_1, w_3\}, \{w_1, w_2\}, \{w_2\}, \{w_3\}$ |
| $f_3$ | $\{w_2\}, \{w_1, w_2\}, \{w_2, w_3\}, \{w_3\}, \{w_1\}$ |

Let $\hat\mu$ match $w_1$ with $\{f_2, f_3\}$, $w_2$ with $\{f_1, f_3\}$ and $w_3$ with $\{f_1, f_2\}$, and let $\mu$ match $w_i$ with $f_i$ for $i = 1, 2, 3$. Then:

1. $\hat\mu$ is a core matching, but it is not individually rational: $f_1$ would drop $w_2$.
2. $\mu$ is setwise stable, hence pairwise stable, but it is not a core matching: $\langle W, F, \hat\mu \rangle$ is a block of $\mu$ in which every agent is strictly better off.

## Depends on

- [Individual rationality of a many-to-many matching](../../many-to-many-stability/many-to-many-matching/definitions/individual-rationality.md)
- [Pairwise stability of a many-to-many matching](../../many-to-many-stability/many-to-many-matching/definitions/pairwise-stability.md)
- [Core of a many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/core.md)
- [Setwise stability of a many-to-many matching](../../many-to-many-stability/many-to-many-matching/definitions/setwise-stability.md)

## Proof depends on

None beyond the statement prerequisites.

Every agent $a$ has $\hat\mu(a) = \{t(a), o(a)\}$, where $\{t(a)\}$ is its best set and the only set it prefers to $\hat\mu(a)$. Explicitly:

- $t(f_1) = w_3$, $t(w_3) = f_2$, $t(f_2) = w_1$, $t(w_1) = f_3$, $t(f_3) = w_2$ and $t(w_2) = f_1$, a single cycle through all six agents;
- $o(a)$ is the agent $b$ with $t(b) = a$.

*The core.* Let $\langle W', F', \mu' \rangle$ be a block of $\hat\mu$.

- Every member keeps $\hat\mu(a)$ or takes $\{t(a)\}$, and both contain $t(a)$, which must then be in the coalition. Following the cycle, all six agents are members.
- Some member $a$ is strictly better off, so $\mu'(a) = \{t(a)\}$ and $a$ drops $o(a) = b$. But $b$ is a member, and both of its options contain $t(b) = a$, which contradicts $\mu'$ being a matching.
- So $\hat\mu$ has no block. It is not individually rational, since $\mathrm{Ch}(\{w_2, w_3\}, P(f_1)) = \{w_3\}$.

*Setwise stability of $\mu$.* $\mu$ is individually rational, as every singleton it assigns is acceptable. Every set an agent prefers to its set at $\mu$ is either its best set or a two-element set whose choice is that best set. So the only choice-closed set $a$ prefers to $\mu(a)$ is $\{t(a)\}$.

In a setwise block every member takes $\{t(a)\}$, and $t(a)$, a new partner, must be a member too. Then $t(a)$ takes $\{t(t(a))\}$, which does not contain $a$, while $a$ keeps $t(a)$, which contradicts $\mu'$ being a matching. So $\mu$ has no setwise block.

*Not in the core.* Each agent's set at $\hat\mu$ is its second-best set, while its set at $\mu$ is its fourth-best. So $\langle W, F, \hat\mu \rangle$ is a block of $\mu$.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 2.1, Example 2.1, and Section 4.1, the discussion of setwise stability in that example. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>
