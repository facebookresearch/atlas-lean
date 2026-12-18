# BJKST hash-compressed $(1 \pm \varepsilon)$-approximation for distinct elements

For every $n \ge 2$, $\varepsilon \in (0, 1/2]$, and $\delta \in (0, 1/2)$, BJKST Algorithm 3 compresses sampled item hashes to compute a $(1 \pm \varepsilon)$-approximation to $F_0$ in $O(\varepsilon^{-2} (\log(1/\varepsilon) + \log\log n) + \log n)$ bits times $\log(1/\delta)$.

## Statement

Let $n \ge 2$, $\varepsilon \in (0, 1/2]$, and $\delta \in (0, 1/2)$. There is a single-pass randomized streaming algorithm (Bar-Yossef–Jayram–Kumar–Sivakumar–Trevisan, Algorithm 3) that, on every stream $x_1, \dots, x_m$ over $\{1, \dots, n\}$ with $F_0$ distinct elements, outputs an estimate $\hat{F}_0$ satisfying

$$
\Pr\bigl[(1 - \varepsilon) F_0 \le \hat{F}_0 \le (1 + \varepsilon) F_0\bigr] \ge 1 - \delta
$$

using space

$$
O\Bigl(\bigl(\varepsilon^{-2} (\log(1/\varepsilon) + \log\log n) + \log n\bigr) \log(1/\delta)\Bigr)
$$

bits, decoupling the $\varepsilon^{-2}$ accuracy factor from the full $\log n$ item-identity width. Here $F_0 = |\{i \in [n] : f_i > 0\}|$ is the number of values with positive frequency $f_i$. Space counts every stored bit, including the random hash functions, as in the source (not the seed-free model of the streaming-algorithm page).

## Proof

If the stream is empty, output $0$. Otherwise draw a pairwise-independent sampling hash $h : \{1, \dots, n\} \to \{0, 1\}^L$ ($L = \lceil \log_2 n \rceil$) and a secondary pairwise-independent compression hash $g : \{1, \dots, n\} \to \{1, \dots, B\}$ with $B = \Theta(\varepsilon^{-4} \log^2 n)$. Maintain a sampling level $z \ge 0$ and a buffer of capacity $t = \lceil c / \varepsilon^2 \rceil$ storing compressed pairs $(g(x), \rho(h(x)))$ (each taking only $O(\log(1/\varepsilon) + \log\log n)$ bits rather than $O(\log n)$ bits) for items with $\rho(h(x)) \ge z$, incrementing $z$ and pruning whenever the buffer reaches size $t$. By a birthday-paradox collision bound over the $O(t)$ sampled elements, $g$ is injective on the surviving sample with constant probability, so $|\text{buffer}| \cdot 2^z$ achieves relative variance $O(\varepsilon^2)$ under pairwise independence of $h$. Taking the median of $O(\log(1/\delta))$ independent runs boosts success probability to $1 - \delta$.

## Depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../frequency-moments-of-data-streams/streaming-algorithm.md)
- [Frequency of an element in a stream](../../frequency-moments-of-data-streams/freq.md)

## Proof depends on

- [Flajolet–Martin trailing-zeros bitmap sketch for distinct elements](flajolet-martin-distinct-elements-sketch.md)
- [Constant-factor estimation of the number of distinct elements](../../streaming-and-memory-hierarchy-models/part-01/constant-factor-estimation-of-the-number-of.md)
- [Median amplification](../../../../../Probability/concentration-inequalities/median-of-means-amplification/measure-real-sample-median-not-mem-icc-l.md)

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, D. Sivakumar, and L. Trevisan, "Counting distinct elements in a data stream", *Proceedings of RANDOM 2002*, LNCS 2483, pp. 1–10, 2002, Section 4, Theorem 3, [https://doi.org/10.1007/3-540-45726-7_1](https://doi.org/10.1007/3-540-45726-7_1).
