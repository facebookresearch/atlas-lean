# Credit without enforcement

In the [two-market money economy with banking](two-market-money-economy-with-banking.md), suppose loans cannot be enforced, so a defaulting borrower is excluded from banking
forever, and lump-sum taxes are infeasible, so $\gamma \ge 1$. Write hats for the choices of a deviator, who trades with money only.

**Definitions.**

- *Unconstrained credit.* A *monetary equilibrium with unconstrained credit* is a triple $(q_b, \hat q_b, i)$ with

    $$\frac{\gamma - \beta}{\beta} = (1-n)\Bigl[\frac{u'(q_b)}{c'(q_s)} - 1\Bigr] + ni,\qquad \frac{\gamma - \beta}{\beta} = (1-n)\Bigl[\frac{u'(\hat q_b)}{c'(q_s)} - 1\Bigr],\qquad \frac{u'(q_b)}{c'(q_s)} = 1 + i,$$

    where $q_s = \frac{1-n}{n}q_b$ and real lending satisfies $0 < \phi\ell = nc'(q_s)q_b < \phi\bar\ell$.

- *Constrained credit.* A *monetary equilibrium with constrained credit* is a triple $(\bar q_b, \hat q_b, \bar\imath)$ satisfying the first two equations with
    $(q_b, i) = (\bar q_b, \bar\imath)$, and $nc'(\bar q_s)\bar q_b = \phi\bar\ell$, where $\bar q_s = \frac{1-n}{n}\bar q_b$ and the real borrowing limit is the source's equation (28),

    $$\phi\bar\ell = \frac{\beta}{(1+\bar\imath)(1-\beta)}\Bigl\{(1-n)\Psi(\bar q_b, \hat q_b) + c'(\bar q_s)\frac{\gamma - \beta}{\beta}\bigl[\hat q_b - (1-n)\bar q_b\bigr]\Bigr\},$$

    with $\Psi$ as below.

**Claim.** In a monetary equilibrium with unconstrained credit and $i > 0$:

- $i = (\gamma - \beta)/\beta$;
- the default gain is nonnegative:

    $$\Psi(q_b, \hat q_b) = u(q_b) - u(\hat q_b) - c'(q_s)(q_b - \hat q_b) \ge 0 .$$

*Proof.*

- *Interest rate.* Substituting the third equation into the first gives $(\gamma - \beta)/\beta = (1-n)i + ni = i$.
- *Deviator's consumption.* The second equation then reads $u'(\hat q_b)/c'(q_s) = 1 + i/(1-n) > 1 + i = u'(q_b)/c'(q_s)$, so $u'(\hat q_b) > u'(q_b)$ and $\hat q_b < q_b$, because $u'$ is strictly decreasing.
- *Default gain.* By strict concavity of $u$ and $q_b > \hat q_b$,

    $$u(q_b) - u(\hat q_b) > u'(q_b)(q_b - \hat q_b) = (1+i)c'(q_s)(q_b - \hat q_b) \ge c'(q_s)(q_b - \hat q_b),$$

    so $\Psi > 0$, and in particular $\Psi \ge 0$. $\square$

The source's Lemma 3 states $\Psi \ge 0$ and derives the formula for $\phi\bar\ell$ from the condition that a borrower prefers repaying to permanent exclusion; the proof of its Proposition 4 uses $i = (\gamma - \beta)/\beta$. The derivation of that formula and its Propositions 4–5 (existence and optimal inflation) are not stated here.

The content of the source's Proposition 2 is part 4 of [monetary equilibrium with enforced credit](monetary-equilibrium-with-enforced-credit.md). Its bargaining variant (Section 4)
and Figure 3 are also not stated. The proofs above are this page's own.

## Depends on

- [Two-market money economy with banking](two-market-money-economy-with-banking.md)
- [Monetary equilibrium with enforced credit](monetary-equilibrium-with-enforced-credit.md)

## Proof depends on

None.

## Sources

- A. Berentsen, G. Camera and C. Waller, "Money, credit and banking", *Journal of Economic Theory* 135(1):171–195, 2007, <https://doi.org/10.1016/j.jet.2006.03.016>, Section 5, equations (27)–(31), Lemma 3, Definitions 2–3, Propositions 4–5 (printed pp.183–187).
