# Knuth's weight for binary search trees

Let $R$ be an additive commutative monoid, such as $\mathbb{R}$, and let $p, q \colon \mathbb{N} \to R$, the key weights $p_k$ and the
gap weights $q_g$. **Knuth's weight** is the function of two natural numbers

$$
w(i, j) = \sum_{i < k \le j} p_k + \sum_{i \le g \le j} q_g.
$$

For $i = j$ it is $q_i$, and for $j < i$ both sums are empty and $w(i, j) = 0$. No weight is assumed to be nonnegative.

For the binary search trees whose cost the interval recurrence with this weight computes, see
[Knuth's interval recurrence gives the least weighted search cost of a binary search tree](interval-cost-knuth-weight-minimal.md).

## Sources

- D. E. Knuth, "Optimum Binary Search Trees", Acta Informatica 1, 1971.
- F. F. Yao, "Efficient Dynamic Programming Using Quadrangle Inequalities", Proceedings of the 12th ACM Symposium on Theory of Computing (STOC), 1980; Section 2 and Example 2 of its technical report version, Xerox PARC CSL-80-4, 1980.
