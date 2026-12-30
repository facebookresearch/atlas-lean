# Polynomial menus capture a constant fraction of optimal revenue

For some fixed fraction $0<\alpha<1$ and some fixed exponent $d$, the revenue approximation complexity for $n$ items satisfies

$$
C(n,1-\alpha) = O(n^d) \qquad (n \to \infty).
$$

Here $C(n,1-\alpha)$ is the smallest menu budget that guarantees a fraction $\alpha$ of optimal revenue for one additive buyer, uniformly over all product distributions of the $n$ item values on $[0,\infty)$. A budget counts entries other than the free option of receiving nothing. The guarantee compares two suprema of expected revenue over incentive-compatible, individually rational mechanisms: the one subject to the budget must be at least $\alpha$ times the unrestricted one, with $\alpha\cdot\infty=\infty$.

## Depends on

- [Menu-size-restricted revenue and the revenue approximation complexity](revenue-approximation-complexity.md)

## Proof depends on

- [Separate selling, grand bundling and optimal revenue for one additive buyer](../multi-item-revenue-maximization/additive-buyer-srev-brev-rev.md)
- [Polynomial menus approximate the revenue of selling separately](polynomial-menus-approximate-separate-selling.md)
- [The better of selling separately and grand bundling is a 6-approximation](../multi-item-revenue-maximization/max-srev-brev-six-approximation.md)
- [One menu entry suffices for grand bundling](../menu-revenue-one.md)

## Sources

- Moshe Babaioff, Yannai A. Gonczarowski and Noam Nisan, *The Menu-Size Complexity of Revenue Approximation* (extended abstract at STOC 2017; journal DOI 10.1016/j.geb.2021.03.001). [Authors’ version, arXiv:1604.06580v4](https://arxiv.org/abs/1604.06580v4), Definitions 1.1–1.2 (p. 3), Corollary 1.4 and the paragraphs immediately before and after it (p. 4), Definitions 2.1–2.4 (pp. 9–10) and footnote 31 (p. 28).
