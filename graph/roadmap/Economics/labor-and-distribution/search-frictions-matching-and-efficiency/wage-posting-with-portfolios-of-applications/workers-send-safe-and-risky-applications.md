
# Workers send safe and risky applications

In the [directed search market with several applications per worker](directed-search-market-with-several-applications-per-worker.md), let $N = 2$. Let the posted wages form a compact set $W \subset (0, 1]$ on which $p$ takes values in $(0, 1)$ and is strictly decreasing. Let $u_1 = \max_{w \in W} p(w)\, w$ and let $\bar w$ be the largest wage attaining it. If a pair $w_1 \le w_2$ in $W$ maximizes $U(w_1, w_2) = p(w_2) w_2 + (1 - p(w_2))\, p(w_1) w_1$ over such pairs, then

$$w_1 \le \bar w \le w_2.$$

So every worker sends a safe application at or below $\bar w$ and a risky application at or above it.

## Depends on

- [Directed search market with several applications per worker](directed-search-market-with-several-applications-per-worker.md)

## Proof depends on

The proof compares a portfolio with a one-application deviation; it cites no outside theorem.

*If $w_1 > \bar w$.* Then $\bar w < w_1 \le w_2$, so $(\bar w, w_2)$ is a feasible pair, and $p(\bar w)\bar w = u_1 > p(w_1) w_1$ because $\bar w$ is the largest maximizer. Since $1 - p(w_2) > 0$, replacing $w_1$ by $\bar w$ raises $U$ strictly.

*If $w_2 < \bar w$.* Replacing $w_2$ by $\bar w$ changes $U$ by

$$\bigl(p(\bar w)\bar w - p(w_2) w_2\bigr) + \bigl(p(w_2) - p(\bar w)\bigr)\, p(w_1) w_1.$$

The first term is nonnegative by the definition of $u_1$. The second is positive because $p$ is strictly decreasing, $\bar w > w_2$, and $p(w_1) w_1 > 0$.

## Sources
- M. Galenianos and P. Kircher, "Directed search with multiple job applications", *Journal of Economic Theory* 144(2):445–471, 2009, <https://doi.org/10.1016/j.jet.2008.06.007> (version read: the authors' accepted manuscript in LSE Research Online, <https://researchonline.lse.ac.uk/id/eprint/29702/>): Section 3.1, Proposition 3.1 and its proof, with Lemma 2.1 for the monotonicity of the queue length on posted wages. This page states the monotonicity of $p$ as a hypothesis.
