# Generating function for marked sizes in $n$-color partitions

Let $P$ be a decidable
predicate on part sizes, and let $A_P(n)$ count, with multiplicity, all parts whose size
satisfies $P$ over all $n$-color partitions of $n$. Then in $\mathbb{Q}[[q]]$, with infinite
sums and products taken coefficientwise,

$$
\sum_{j \ge 1,\ P(j)} \frac{j q^j}{1-q^j} =
\Big(\prod_{j \ge 1} (1-q^j)^j\Big) \sum_{n \ge 0} A_P(n)q^n.
$$

The sum over marked sizes is encoded by zero terms at unmarked sizes. This generalizes the
size-marking argument of Sharma and Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Theorems 4, 5 and 7.
