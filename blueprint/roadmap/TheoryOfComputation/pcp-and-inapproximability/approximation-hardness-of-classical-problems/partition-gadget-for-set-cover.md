# Partition gadget for Set Cover hardness

Let $\Gamma$ be a finite set of labels, $U$ a finite universe and $t$ a natural number. A *partition gadget* over $\Gamma$ is a family of subsets $S_b \subseteq U$ for $b \in \Gamma$. It *separates up to $t$ labels* if for all disjoint $P, Q \subseteq \Gamma$ with $|P| + |Q| \le t$ some point of $U$ lies in every $S_b$ with $b \in P$ and in no $S_b$ with $b \in Q$.

## Remarks

Equivalently, no family of at most $t$ sets, each of the form $S_b$ or $U \setminus S_{b'}$, with no index used both ways, covers $U$. At $t = 0$ only $P = Q = \varnothing$ is tested, so a gadget that separates up to $0$ labels has a nonempty universe.

## Sources

- C. Lund and M. Yannakakis, "On the Hardness of Approximating Minimization Problems", Journal of the ACM 41(5), 1994.
- U. Feige, "A Threshold of ln n for Approximating Set Cover", Journal of the ACM 45(4), 1998.
