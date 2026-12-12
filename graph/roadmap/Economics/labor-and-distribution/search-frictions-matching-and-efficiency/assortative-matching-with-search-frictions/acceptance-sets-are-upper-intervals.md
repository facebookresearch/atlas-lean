
# Acceptance sets are upper intervals with an indifferent threshold partner

In the [marriage model with search frictions](search-equilibrium-in-the-ntu-marriage-model.md), assume Assumption 1: $f(x, y)$ is strictly increasing in $y$. Then in every search equilibrium $(V, M, u)$ and for every type $x$:

1. $0 \le V(x) \le f(x, 1)$;
2. $A(x) = [a(x), 1]$, where $a(x) = \min A(x)$, and type $x$ is strictly willing to accept every $z > a(x)$: $f(x, z) > V(x)$;
3. if $a(x) > 0$ then $f(x, a(x)) = V(x)$, and if $a(x) = 0$ then $f(x, 0) \ge V(x)$;
4. $\Omega(x) = \{ y : a(y) \le x \}$ and $M(x) = \{ y : y \ge a(x),\ x \ge a(y) \}$.

## Depends on

- [Search equilibrium in the marriage model with nontransferable utility](search-equilibrium-in-the-ntu-marriage-model.md)

## Proof depends on

The proof uses only the definition, Assumption 1 and the continuity of $f$; it cites no outside theorem. *Part 1.* Let $m = \int_{M(x)} u(y)\, dy \ge 0$. If $m = 0$ the (values) formula gives $V(x) = 0 < f(x, 1)$. Otherwise $0 < f(x, y) \le f(x, 1)$ for all $y$ gives $0 \le V(x) \le f(x, 1)\, m / (\kappa + m) < f(x, 1)$, because $\kappa > 0$ and $f(x, 1) > 0$. *Part 2.* By part 1, $1 \in A(x)$. The set $A(x) = \{ y : f(x, y) \ge V(x) \}$ is closed because $f(x, \cdot)$ is continuous, so it has a minimum $a(x)$. If $y \in A(x)$ and $z > y$, then $f(x, z) > f(x, y) \ge V(x)$ by Assumption 1, so $A(x)$ contains $[a(x), 1]$, every point of $(a(x), 1]$ is strictly acceptable, and no $y < a(x)$ lies in $A(x)$ by minimality. *Part 3.* If $a(x) > 0$, then $f(x, y) < V(x)$ for $y < a(x)$, and letting $y \uparrow a(x)$ gives $f(x, a(x)) \le V(x)$; with $a(x) \in A(x)$ this is equality. *Part 4.* By definition $y \in \Omega(x)$ exactly when $x \in A(y) = [a(y), 1]$, that is $a(y) \le x$, and $M(x) = A(x) \cap \Omega(x)$.

## Sources
- L. Smith, "The marriage model with search frictions", *Journal of Political Economy* 114(6):1124–1144, 2006, <https://doi.org/10.1086/510440> (version read: the author's copy with the journal pagination, <https://users.ssc.wisc.edu/~lones/wp-content/uploads/2016/12/marriage-JPE.pdf>): Lemma 1 (monotonic preferences) and Lemma 4 (marginal partners) with its proof. The source writes the opportunity set in Lemma 4 as $\{ y : y \ge a(x) \}$ and the indifference $f(x, a(x)) = V(x)$ without the case $a(x) = 0$; this page states the opportunity set from its definition and separates that case.
