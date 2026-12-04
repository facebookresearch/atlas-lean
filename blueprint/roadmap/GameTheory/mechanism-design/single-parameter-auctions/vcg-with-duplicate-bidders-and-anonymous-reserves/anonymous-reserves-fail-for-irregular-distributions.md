# Anonymous reserves fail for irregular distributions

Regularity cannot be dropped from the [anonymous-reserve result](vickrey-with-an-anonymous-reserve-4-approximates-the-optimal-single-item-revenue.md): for each $n$, let bidder $i \in \{1, \dots, n\}$ have value $1/i$ with probability $1/n$ and $0$ otherwise, independently. Then the ratio of the optimal expected revenue to the largest expected revenue of the Vickrey auction with a common reserve tends to infinity, of order $\log n$.

## Depends on

- [Vickrey with an anonymous reserve 4-approximates the optimal single-item revenue](vickrey-with-an-anonymous-reserve-4-approximates-the-optimal-single-item-revenue.md)

## Proof depends on

None.

## Expansion

A good expansion shows that sequential posted prices $1/i$ earn about $(\log n)/n$, a lower bound on the optimal revenue, and that the Vickrey auction with any common reserve earns $O(1/n)$: a reserve in $(1/(k+1), 1/k]$ sells only to bidders $1, \dots, k$, earning at most $r \cdot k/n$ from the reserve, and the second-highest value is positive with probability $O(1/n)$ and then at most $1$. Atoms are allowed here; the source's general model assumes densities, and the cited paper uses discrete distributions.

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 5, Proposition 5.3 (cited from Chawla, Hartline and Kleinberg, EC 2007) and its proof idea.
