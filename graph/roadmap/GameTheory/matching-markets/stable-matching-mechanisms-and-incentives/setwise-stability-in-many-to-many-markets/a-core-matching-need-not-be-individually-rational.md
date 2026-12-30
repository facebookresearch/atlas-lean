# A core matching need not be individually rational

Consider the [finite many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md) with workers $W = \{w_1, w_2, w_3\}$ and firms $F = \{f_1, f_2, f_3\}$, in which each agent ranks the following sets from best to worst, all above $\emptyset$, and ranks every other nonempty set below $\emptyset$:

| agent | ranking |
|---|---|
| $w_1$ | $\{f_3\}, \{f_2, f_3\}, \{f_1, f_3\}, \{f_1\}, \{f_2\}$ |
| $w_2$ | $\{f_1\}, \{f_1, f_3\}, \{f_1, f_2\}, \{f_2\}, \{f_3\}$ |
| $w_3$ | $\{f_2\}, \{f_1, f_2\}, \{f_2, f_3\}, \{f_3\}, \{f_1\}$ |
| $f_1$ | $\{w_3\}, \{w_2, w_3\}, \{w_1, w_3\}, \{w_1\}, \{w_2\}$ |
| $f_2$ | $\{w_1\}, \{w_1, w_3\}, \{w_1, w_2\}, \{w_2\}, \{w_3\}$ |
| $f_3$ | $\{w_2\}, \{w_1, w_2\}, \{w_2, w_3\}, \{w_3\}, \{w_1\}$ |

Let $\hat\mu$ match $w_1$ with $\{f_2, f_3\}$, $w_2$ with $\{f_1, f_3\}$ and $w_3$ with $\{f_1, f_2\}$, and let $\mu$ match $w_i$ with $f_i$ for $i = 1, 2, 3$. Then:

1. $\hat\mu$ is a [core matching](../../many-to-many-stability/many-to-many-matching/definitions/core.md), but it is not [individually rational](../../many-to-many-stability/many-to-many-matching/definitions/individual-rationality.md): $f_1$ would drop $w_2$.
2. $\mu$ is [setwise stable](../../many-to-many-stability/many-to-many-matching/definitions/setwise-stability.md) and [pairwise stable](../../many-to-many-stability/many-to-many-matching/definitions/pairwise-stability.md), but it is not a core matching: $\langle W, F, \hat\mu \rangle$ is a [block](../../many-to-many-stability/many-to-many-matching/definitions/block.md) of $\mu$ in which every agent is strictly better off.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 2.1, Example 2.1, and Section 4.1, the discussion of setwise stability in that example. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>
