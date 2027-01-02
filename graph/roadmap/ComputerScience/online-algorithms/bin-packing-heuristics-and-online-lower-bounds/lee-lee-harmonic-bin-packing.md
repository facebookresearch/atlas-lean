# Lee–Lee: the Harmonic bin-packing algorithm and the bounded-space lower bound

Lee and Lee introduced the Harmonic algorithm for online bin packing, which packs items of size in $(1/(j+1), 1/j]$ only with items of the same class, and proved that its asymptotic ratio tends to $h_\infty \approx 1.69103$, the best possible for any online algorithm with a bounded number of open bins.

**Theorem (Lee and Lee, 1985).** Items have real sizes in $(0, 1]$ and bins have capacity $1$; an online algorithm assigns each arriving item irrevocably to a bin with enough remaining room. An online algorithm is *bounded-space* if there is a constant $K$ such that at every time at most $K$ bins are *open* (eligible to receive items), and a bin that is closed is never reopened. For an algorithm $A$ and a finite list $L$ let $A(L)$ be the number of bins used and $\mathrm{OPT}(L)$ the minimum number of bins; the asymptotic ratio is

$$
R^{\infty}_A = \lim_{N \to \infty} \sup \Big\{ \frac{A(L)}{\mathrm{OPT}(L)} : \mathrm{OPT}(L) \ge N \Big\}.
$$

For an integer $k \ge 2$, *Harmonic$_k$* partitions $(0, 1]$ into the classes $I_j = (1/(j+1), 1/j]$ for $1 \le j \le k - 1$ and $I_k = (0, 1/k]$; items of class $j \le k - 1$ are packed $j$ per bin into bins holding only class-$j$ items, and items of class $k$ are packed by Next Fit into bins holding only class-$k$ items. Let $t_1 = 2$ and $t_{i+1} = t_i(t_i - 1) + 1$ (so $t_i = 2, 3, 7, 43, \dots$) and

$$
h_\infty = \sum_{i=1}^{\infty} \frac{1}{t_i - 1} = 1 + \frac{1}{2} + \frac{1}{6} + \frac{1}{42} + \cdots \approx 1.69103 .
$$

Then (i) every bounded-space online algorithm $A$ satisfies $R^{\infty}_A \ge h_\infty$; in particular $R^{\infty}_{\mathrm{Harmonic}_k} \ge h_\infty$ for every $k$, and (ii) $R^{\infty}_{\mathrm{Harmonic}_k} \to h_\infty$ as $k \to \infty$.

## Expansion

Harmonic$_k$ keeps one open bin per class, so it is bounded-space with $K = k$. For the upper bound, give each item of class $j \le k - 1$ weight $1/j$ and each item of class $k$ weight $\frac{k}{k-1}$ times its size; then the number of bins used is at most the total weight plus $k$ (one partially filled bin per class), and the supremum of the weight fitting in a single bin is approached by the greedy choice of items just above $1/t_1, 1/t_2, \dots$, giving at most $\sum_{i} 1/(t_i - 1)$ plus a term tending to $0$ as $k \to \infty$. For the lower bound, fix $m$ and a small $\varepsilon > 0$ with $\sum_{i \le m} (1/t_i + \varepsilon) \le 1$; the adversary presents, for a large $n$, $n$ items of size $1/t_m + \varepsilon$, then $n$ items of size $1/t_{m-1} + \varepsilon$, and so on up to $n$ items of size $1/t_1 + \varepsilon$ (smallest items first). Since at most $K$ bins are open when a new group starts, all but at most $K$ of the bins holding items of a group receive no later, larger items; a bin holds at most $t_i - 1$ items of size $1/t_i + \varepsilon$, so the algorithm uses at least $\sum_{i \le m} (n/(t_i - 1) - K)$ bins, while the optimum packs one item of each size per bin and uses $n$ bins. Letting $n \to \infty$ and then $m \to \infty$ gives $h_\infty$.

A formal development needs the weighting function argument, the extremal property of the Sylvester-type sequence $t_i$ for the maximum bin weight, and the adversary construction against algorithms with at most $K$ open bins.

Key unstated prerequisites needed before this node is ready for formalization:

- Next Fit and its bound on the number of bins in terms of total size, used for the small items of class $k$.
- The weighting-function method for asymptotic ratios of online bin-packing algorithms.
- The extremal lemma: among multisets of items fitting into one bin, the supremum of the total weight is approached by items just above $1/t_1, 1/t_2, \dots$ (it can also be attained: for $k = 2$ by two items of size $1/2$).
- The adversary argument for bounded-space algorithms.

## Depends on

- [Next Fit and First Fit](next-fit-and-first-fit.md)

## Proof depends on

- [Next Fit and First Fit](next-fit-and-first-fit.md)

## Sources

- C. C. Lee and D. T. Lee, "A simple on-line bin-packing algorithm", *Journal of the ACM* 32(3) (1985), 562–572, [https://doi.org/10.1145/3828.3833](https://doi.org/10.1145/3828.3833) (main theorems: the asymptotic ratio of the Harmonic algorithm and the lower bound for bounded-space online algorithms).
