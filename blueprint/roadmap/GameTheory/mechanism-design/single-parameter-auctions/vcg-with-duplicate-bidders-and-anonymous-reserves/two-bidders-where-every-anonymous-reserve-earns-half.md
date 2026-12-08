# Two bidders where every anonymous reserve earns half

In a single-item setting, let bidder $1$ have value $1$ and bidder $2$ a value from the equal-revenue distribution $F_2(z) = 1 - 1/z$ on $[1, \infty)$. Then the Vickrey auction with any common reserve $r \ge 0$ earns expected revenue at most $1$, while for every $H > 1$ the truthful mechanism that offers bidder $2$ the price $H$ and otherwise sells to bidder $1$ at price $1$ earns $2 - 1/H$. The ratio $2 - 1/H$ of the two revenues tends to $2$ as $H \to \infty$; these distributions lie outside the hypotheses of the [anonymous-reserve result](vickrey-with-an-anonymous-reserve-4-approximates-the-optimal-single-item-revenue.md).

## Proof sketch

If $r \le 1$, both bidders meet the reserve, bidder $2$ wins almost surely and pays $\max\{r, 1\} = 1$. If $r > 1$, only bidder $2$ can win, paying $r$ with probability $1/r$. The posted-price mechanism earns $H \cdot (1/H) + 1 \cdot (1 - 1/H)$.

## Depends on

- [Vickrey with an anonymous reserve 4-approximates the optimal single-item revenue](vickrey-with-an-anonymous-reserve-4-approximates-the-optimal-single-item-revenue.md)

## Proof depends on

None.

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 5, Example 5.2.
