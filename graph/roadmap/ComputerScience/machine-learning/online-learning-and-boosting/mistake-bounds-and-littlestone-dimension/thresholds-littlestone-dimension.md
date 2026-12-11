# Thresholds: VC dimension one but Littlestone dimension $d$ on $2^d$ points and infinite on the unit interval

For $a \in \mathbb{R}$, let $h_a(x) = \mathbf{1}[x < a]$ be the threshold function on the real line. Then:

1. the class $\{h_a : a \in \mathbb{R}\}$ of thresholds over $\mathbb{R}$ has VC dimension $1$ and is PAC learnable;
2. for every integer $d \ge 2$, the class of thresholds over $2^d$ points has Littlestone dimension $d$;
3. the class $\{x \mapsto \mathbf{1}[x < a] : a \in [0, 1]\}$ of thresholds on the interval $[0, 1]$ has VC dimension $1$ and infinite Littlestone dimension.

## Proof sketch

A single point $c$ is shattered, by $h_{c+1}$ and $h_{c-1}$. Two points $c_1 \le c_2$ are not: a threshold that labels $c_1$ with $0$ labels $c_2$ with $0$ as well. For the Littlestone dimension, the tree with root $1/2$, children $1/4$ and $3/4$, grandchildren $1/8$, $3/8$, $5/8$ and $7/8$, and so on, is shattered by the thresholds on $[0, 1]$, and by the density of the reals it can be made arbitrarily deep.

## Depends on

- [Littlestone's theorem for arbitrary label sets: optimal mistake bound equals the multiclass Littlestone dimension](multiclass-littlestone-theorem.md)

## Sources

- Shai Shalev-Shwartz and Shai Ben-David, "Understanding Machine Learning: From Theory to Algorithms", Cambridge University Press, 2014, read in the authors' copy at https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf: Example 6.1 and Lemma 6.1, pp. 67–68 (thresholds over $\mathbb{R}$ are PAC learnable); Example 6.2, p. 69, and Section 6.3.1, p. 70 (their VC dimension is $1$); Example 21.4, p. 292 (the thresholds on $[0, 1]$ have infinite Littlestone dimension, with the tree above); Section 21.1.1, p. 293 (that class has VC dimension $1$).
- Z. Chase, S. Moran and A. Yehudayoff, "Replicability and Stability in Learning", FOCS 2023, read in arXiv:2304.03757: Theorem 5 and the sentence after it (the thresholds over $2^d$ points have Littlestone dimension $d$).
- Nick Littlestone, "Learning Quickly When Irrelevant Attributes Abound: A New Linear-Threshold Algorithm", Machine Learning 2(4), 1988, https://doi.org/10.1007/BF00116827: Theorem 2, p. 291 (the optimal mistake bound of a finite class is at most $\log_2$ of its size), and Example 3, pp. 295–296 (the thresholds on $\{1, \dots, 2^n - 1\}$ have VC dimension $1$ and optimal mistake bound $n$).
