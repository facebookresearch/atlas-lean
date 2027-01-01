# Discrete Fréchet distance by dynamic programming

Let $\pi = (p_1, \dots, p_n)$ and $\sigma = (q_1, \dots, q_m)$ be nonempty sequences of points in a metric space $X$, for instance $\mathbb{R}^d$, and let $d_F(\pi, \sigma)$ be their [discrete Fréchet distance](discrete-frechet-distance.md), with $\mathrm{dist}(p_x, q_y)$ in place of $\|p_x - q_y\|$. Fill a table on $\{1, \dots, n\} \times \{1, \dots, m\}$ by $f(1,1) = \mathrm{dist}(p_1, q_1)$ and, for $(x, y) \ne (1, 1)$,

$$f(x, y) = \max\big(\mathrm{dist}(p_x, q_y), \min(f(x-1, y), f(x, y-1))\big),$$

with $f(0, y) = f(x, 0) = \infty$, so that a cell in the first row or column uses its only predecessor; there is no diagonal predecessor. At each cell other than $(1, 1)$ record a predecessor attaining the minimum. Then $f(n, m) = d_F(\pi, \sigma)$, and following the recorded predecessors back from $(n, m)$ gives a walk, advancing one coordinate at a time, whose leash length is $d_F(\pi, \sigma)$.

## Remarks

Har-Peled, §33.1.2.1 and Lemma 33.1.3, also give an $O(nm)$ running time for the value and a realizing walk in fixed Euclidean dimension. This complexity bound is not part of the linked theorem.

## Sources

- S. Har-Peled, *Geometric Approximation Algorithms*, revised online chapter "Fréchet distance: How to walk your dog" (Chapter 33), <https://sarielhp.org/book/chapters/frechet.pdf>: Section 33.1.2.1, the recurrence for $f(x, y)$, and Lemma 33.1.3 ($O(nm)$ time)
