# Evolutionary fitness as a ranking order of strategies

**Setting.** Inherited units (strategies) $v$ range over a compact metric space $V$ with Borel $\sigma$-algebra $\Sigma$. The presence of a set $A \in \Sigma$ at time $t$ is a finite Borel measure $\mu^{(t)}(A)$, smooth in $t$, uniformly bounded ($\mu^{(t)}(V) \le c$), with $\mu^{(t)}(A) \to 0$ meaning extinction of $A$.

**Definitions.**

- $A$ is **selected** if $\mu^{(t)}(V \setminus A) \to 0$ while $\mu^{(t)}(A) \not\to 0$.
- $A$ is **better than** $B$ ($A \succ B$) if $\mu^{(t)}(A) > 0$ for all large $t$ and $\mu^{(t)}(B)/\mu^{(t)}(A) \to 0$; $A$ is **strongly better** than $B$ if $A \succ B$ and every subset of $A$ of positive measure is better than $B$. Both relations are transitive and antisymmetric (partial orders).
- Let every neighbourhood of the strategies $v$ and $w$ have positive measure. Then $v$ is better than $w$ ($v \succ w$) if some neighbourhoods $O(v)$, $O(w)$ satisfy $O(v)$ strongly better than $O(w)$.
- A functional $J$ on $V$ is an **evolutionary fitness** if $J(v) > J(w)$ implies $v \succ w$.

Under boundedness, $v \succ w$ forces the measure of some neighbourhood of $w$ to vanish, and every set $A \in \Sigma$ whose closure contains no global maximiser of an evolutionary fitness $J$ has $\mu^{(t)}(A) \to 0$: only global maximisers survive in the long run (the variational principle of selection).

**Theorem (density criterion).** Suppose $\mu^{(t)}$ has a density $\eta(v, t)$ with respect to a fixed measure $\mu^*$, let every neighbourhood of $v$ and $w$ have positive measure, and let $\mu^*$ be finite on some neighbourhood of $w$. If there are neighbourhoods $O(v)$ and $O(w)$ such that

$$\frac{\eta(w', t)}{\eta(v', t)} \to 0 \quad \text{uniformly in } v' \in O(v),\ w' \in O(w), \quad t \to \infty,$$

then $v \succ w$.

## Remarks

The source defines $A \succ B$ by $\lim_{t \to \infty} \mu^{(t)}(B)/\mu^{(t)}(A) = 0$ (Definition 2, p. 4679), which presupposes $\mu^{(t)}(A) \ne 0$ for large $t$ and leaves it implicit; it shows that the relation is transitive and that "it is impossible that ($A \succ B$) and ($B \succ A$)", so that it is "a partial ranking order" (p. 4679). Its strong ranking reads "Set A is strongly better than set B if A is better than B and any μ-nonzero subset of A is better than B", and "the strong ranking satisfies the properties of transitivity and anti-symmetry" (Definition 3, p. 4680). The ranking of strategies assumes "Let any neighbourhood of elements v and w be μ-nonzero" (Definition 4, p. 4681), and the survival of the global maximisers is the remark after Definition 5 (p. 4681).

The source states the density criterion for "some fixed measure" $\mu^*$ (Assumption 5, p. 4682; Theorem 1, p. 4683). Its proof writes $\mu^*(O(w)) = \alpha > 0$ and concludes from $\mu^{(t)}(O(w))/\mu^{(t)}(A) < \varepsilon\alpha/\gamma$ that the ratio becomes arbitrarily small (Appendix A, pp. 4695–4696), treating $\alpha$ as a finite number, and so leaves implicit that $\mu^*$ is finite near $w$; see the Expansion.

## Expansion

Uniform convergence lets the ratio bound pass under the integral $\mu^{(t)}(B) = \int_B \eta\, d\mu^*$ for every positive-measure subset of $O(v)$, with $\mu^*(O(w))$ finite, which is exactly the strong ranking. Uniformity cannot be dropped: for $\partial_t \rho = k(v,t)\rho - \rho\int_0^1 k\rho\,dv$ with $k = vt\,e^{-vt}$, the density tends to $0$ at every $v$ while $\mu^{(t)}([0,1]) \equiv 1$. The ranking may depend on initial conditions, as a cyclic three-species replicator example shows.

Derived here, not stated in the source: neither added condition can be dropped. If $\mu^{(t)}(B)/\mu^{(t)}(A)$ were read as $0$ when $\mu^{(t)}(A) = 0$, the empty set would be better than every set, and for $\mu^{(t)}$ a unit point mass at every time, $V \succ \emptyset$ and $\emptyset \succ V$ but not $V \succ V$, so the relation would not be transitive. Without local finiteness the density criterion fails: on $V = [0, 1]$ with $v = 1$ and $w = 0$, let $\mu^*$ be Lebesgue measure on $[1/2, 1]$ plus $n^2$ times the unit point mass at $1/n$ for each $n \ge 3$, so that $\mu^*$ is infinite on every neighbourhood of $w$. Let $(\varphi_n)_{n \ge 3}$ be a smooth partition of unity on $[0, \infty)$ with $\varphi_n$ vanishing outside $(n - 4, n - 2)$, and let $\eta = 1$ on $[1/2, 1]$, $\eta(1/n, t) = n^{-2}\bigl(\varphi_n(t) + 2^{-n}e^{-t}\bigr)$ for $n \ge 3$, and $\eta = 0$ elsewhere. The presence is Lebesgue measure on $[1/2, 1]$ plus the mass $\varphi_n(t) + 2^{-n}e^{-t}$ at each point $1/n$. It is bounded by $7/4$, and it is smooth in $t$ on every set, since on a bounded time interval only finitely many $\varphi_n$ are nonzero. Every neighbourhood of $v$ and of $w$ has positive presence at every time $t \ge 0$: a neighbourhood of $w$ contains points $1/n$, each of mass at least $2^{-n}e^{-t}$. On $O(v) = [1/2, 1]$ and $O(w) = [0, 1/3]$ the density ratio is at most $(t + 2)^{-2} + e^{-t}/72$, since $\varphi_n(t) \ne 0$ forces $n > t + 2$, so it tends to $0$ uniformly. Yet a neighbourhood of $w$ containing $[0, \delta)$ has presence at least $1$ once $t \ge 1/\delta$, since then every $n$ with $\varphi_n(t) \ne 0$ has $1/n < \delta$, while every set has presence at most $7/4$; so $v$ is not better than $w$.

## Sources

- O. Kuzenkov, A. Morozov, *Towards the construction of a mathematically rigorous framework for the modelling of evolutionary fitness*, Bull. Math. Biol. 81 (2019), 4675–4700 (Assumptions 1–5, pp. 4678–4682; Definitions 1–5, pp. 4679–4681, with the remarks after Definitions 2, 3 and 5; Example 1; Theorem 1, p. 4683, and its proof, Appendix A, pp. 4695–4696; Example 2). <https://doi.org/10.1007/s11538-019-00602-3> (PMCID: PMC6874698)
