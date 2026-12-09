# Local Lipschitz bound for concave functions

Let $f : \mathbb R^d \to \mathbb R$ be concave and let $s \ne s'$ with $|s - s'| \le 1$. Then, with $e = (s' - s)/|s - s'|$,

$$|f(s) - f(s')| \le |s - s'| \max\bigl(f(s) - f(s + e),\ f(s') - f(s' - e)\bigr).$$

## Depends on

- [Discrete-time utility maximization with utility on the whole real line](discrete-time-utility-maximization-problem.md)

## Proof depends on

- [Discrete-time utility maximization with utility on the whole real line](discrete-time-utility-maximization-problem.md)

## Proof

Let $h = |s - s'| \in\, ]0, 1]$. The point $s'$ lies on the segment from $s$ to $s + e$: $s' = (1 - h) s + h (s + e)$. Concavity gives $f(s') \ge (1 - h) f(s) + h f(s + e)$, that is, $f(s) - f(s') \le h (f(s) - f(s + e))$. Exchanging the roles of $s$ and $s'$, so that $e$ becomes $-e$, gives $f(s') - f(s) \le h (f(s') - f(s' - e))$. Together these bound $|f(s) - f(s')|$ by $h$ times the larger of the two brackets.

## Sources

- M. Rásonyi and Ł. Stettner, "On utility maximization in discrete-time financial market models", *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, read from the IMS electronic reprint arXiv:math/0505243v1: Section 6, Proposition 6.3 and its proof.
