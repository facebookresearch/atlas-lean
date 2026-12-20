# Proportional response converges at rate one over t

In the setting of [proportional response dynamics and Shmyrev's objective](proportional-response-dynamics-and-shmyrev-objective.md), let $b(t)$ be the proportional response dynamics from a positive bid matrix $b(0) \in S$, and let $b^\star$ minimize $\varphi$ over the compact set $S$.

**Theorem.**

1. $\varphi(b(t+1)) \le \varphi(b(t))$ for every $t \ge 0$;
2. For every $N \ge 1$,

    $$\sum_{t=1}^{N} \bigl(\varphi(b(t)) - \varphi(b^\star)\bigr) \le D(b^\star \,\|\, b(0)),$$

    and hence $\varphi(b(N)) - \varphi(b^\star) \le D(b^\star \,\|\, b(0))/N$;

3. if $b_{ij}(0) = B_i/m$ for all $i, j$, then $D(b^\star \,\|\, b(0)) \le \log(mn)$, so $\varphi(b(N)) - \varphi(b^\star) \le \log(mn)/N$ for $N \ge 1$.

**Proof.** Argue as in the proof of the rate of the Bregman gradient method, with $X = S$ and $f = \varphi$: that proof uses $\omega$ and $f$ only through their convexity on $X$ and their derivatives at the iterates, and the iterates lie in $X^o$. Since the budgets sum to one, $S$ is a nonempty compact convex subset of the probability simplex in $\mathbb{R}^{n \times m}$; its affine hull is $\{b : \sum_j b_{ij} = B_i \text{ for all } i\}$, and its relative interior $X^o$ consists of the positive bid matrices in $S$. Every iterate is a positive matrix in $S$: if $b(t)$ is positive, then $p_j(t) > 0$ and $x_{ij}(t) > 0$, so each $b_{ij}(t+1)$ is positive because every $u_{ij} > 0$, and $\sum_j b_{ij}(t+1) = B_i$; induct from $b(0)$. By facts 1 and 2 of the definitions page, $\varphi$, a function on all of $\mathbb{R}^{n \times m}$, is convex on $S$ and differentiable at every positive $b \in S$. Take $\omega(b) = \sum_{i,j} b_{ij} \log b_{ij}$ with $0 \log 0 = 0$, extended to all of $\mathbb{R}^{n \times m}$ by giving entries $\le 0$ the value $0$; it is convex on $S$ and differentiable at the positive matrices, and by fact 3 its Bregman divergence $V_b(a)$, for $a \in S$ and positive $b \in S$, is $D(a \,\|\, b)$. The relative smoothness condition with $\gamma = 1$, $\varphi(a) \le \ell_\varphi(a; b) + D(a \,\|\, b)$ for $a \in S$ and positive $b \in S$, follows from the identity $\varphi(a) = \ell_\varphi(a; b) + D(p(a) \,\|\, p(b))$ of [proportional response is entropic mirror descent](proportional-response-is-entropic-mirror-descent.md) and the log-sum inequality applied, for each good $j$, to the bids $(a_{ij})_i$ and $(b_{ij})_i$, which gives $p_j(a) \log (p_j(a)/p_j(b)) \le \sum_i a_{ij} \log (a_{ij}/b_{ij})$. By the same page each step of the dynamics is the step of the Bregman gradient method for $\varphi$ on $S$ with $\gamma = 1$, and, as shown above, every iterate $b(t)$ is positive, so all iterates lie in $X^o$. The minimizer $b^\star$ exists because $\varphi$ is continuous on the compact set $S$; it may lie on the boundary of $S$, which that argument allows, and $D(b^\star \,\|\, b(0))$ is computed with $0 \log 0 = 0$. Parts 1 and 2 are then the rate of the Bregman gradient method under relative smoothness. For part 3,

$$D(b^\star \,\|\, b(0)) = \log m + \sum_{i,j} b^\star_{ij} \log b^\star_{ij} - \sum_i B_i \log B_i \le \log m + \log n,$$

because $\sum_{i,j} b^\star_{ij} \log b^\star_{ij} \le 0$ and $-\sum_i B_i \log B_i \le \log n$ for budgets summing to one.

## Depends on

- [Proportional response dynamics and Shmyrev's objective](proportional-response-dynamics-and-shmyrev-objective.md)

## Proof depends on

- [Proportional response is entropic mirror descent](proportional-response-is-entropic-mirror-descent.md)
- [Rate of the Bregman gradient method under relative smoothness](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman-gradient-method-relative-smoothness-rate.md)
- [Log-sum inequality](../../../../InformationTheory/information-inequalities/sum-mul-log-sum-div-sum-le-sum-mul-log-d.md)
- [The Bregman divergence of the entropy is the Kullback–Leibler divergence](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman-entropy-eq.md)
- [Three-point identity for Bregman divergences](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman-three-point.md)
- [Optimality criterion for convex problems](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/is-min-on-iff-forall-fderiv-nonneg.md)
- [First-order condition for convexity](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)

## Sources

- B. Birnbaum, N. R. Devanur and L. Xiao, "Distributed algorithms via gradient descent for Fisher markets", in *Proceedings of the 12th ACM Conference on Electronic Commerce (EC '11)* (San Jose, June 5–9, 2011), <https://doi.org/10.1145/1993574.1993594>: Sections 1.1–1.2 (linear Fisher market and the dynamics (1)), Section 2 (program (2), the generalized gradient method (7), condition (8), Theorems 3 and 6, Lemma 7), Sections 3–4 (proofs, Lemma 11) and Lemma 13 with the bounds (13)–(15).
