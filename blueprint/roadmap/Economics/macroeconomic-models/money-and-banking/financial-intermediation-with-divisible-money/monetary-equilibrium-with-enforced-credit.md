# Monetary equilibrium with enforced credit

In the [two-market money economy with banking](two-market-money-economy-with-banking.md), suppose $u$ and $c$ are continuously differentiable, and let

$$R(q) = \frac{u'(q)}{c'\bigl(\frac{1-n}{n}q\bigr)} .$$

1. *Enforced credit.* Let $\gamma > \beta$, and let $q_b$ be buyers' consumption defined by the source's characterization of a stationary monetary equilibrium with enforced credit, with $i = (\gamma - \beta)/\beta$:

    $$\frac{\gamma - \beta}{\beta} = R(q_b) - 1 .$$

    This equation has a unique solution $q_b \in (0, q^*)$. It is strictly decreasing in $\gamma$, and $q_b \to q^*$ as $\gamma \to \beta$.

2. *Without intermediation.* Let $\tilde q_b$ be buyers' consumption without banks, defined by the source's equation

    $$\frac{\gamma - \beta}{\beta} = (1 - n)\bigl[R(\tilde q_b) - 1\bigr].$$

    Then $\tilde q_b < q_b$.

3. *Welfare.* With $f(q) = (1 - n)u(q) - nc\bigl((1 - n)q/n\bigr)$, $f(q_b) > f(\tilde q_b)$. So the welfare criterion of the model, which is $f$ of buyers' consumption divided by $1 - \beta$ plus a term in $x^*$ common to both economies, is strictly higher with financial intermediation.
4. *Indifference to borrowing.* Consider an agent who, from some date on, never borrows again but keeps depositing and consumes the same $q_b$. Suppose,
    as the source's proof of its Proposition 2 computes, that this agent works $\bar h - h = \gamma nc'(q_s)q_b$ more expected second-market hours at that date and
    $h - \breve h = nc'(q_s)q_b\gamma(1-\beta)/\beta$ fewer in every later period. Then the discounted total change, $\bar h - h + \beta(\breve h - h)/(1 - \beta)$, is zero.
    So the agent is indifferent between borrowing and carrying the equivalent money.

The source states parts 1–3 as its Proposition 1, equation (23) and Corollary 1. Part 4 is the content of the proof of its Proposition 2, which the source states as the claim that the gain from intermediation comes from paying interest on idle balances, not from relaxing borrowers' liquidity constraints. Its Figure 2, a numerical welfare comparison, is not stated here.

## Depends on

- [Two-market money economy with banking](two-market-money-economy-with-banking.md)

## Proof depends on

None.

## Sources

- A. Berentsen, G. Camera and C. Waller, "Money, credit and banking", *Journal of Economic Theory* 135(1):171–195, 2007, <https://doi.org/10.1016/j.jet.2006.03.016>, Section 4, equations (19)–(23), Definition 1, Proposition 1, Corollary 1 and Proposition 2, and the Appendix proof of Proposition 2, equations (32)–(34) (printed pp.180–182, 188–190).
