# Interval evaluation is exact for single occurrences

Let $\mathbb F \subseteq \mathbb R \cup \{-\infty, +\infty\}$ be a finite set with $+\infty \in \mathbb F$ and $-\mathbb F = \mathbb F$, whose elements are called floating-point numbers. Let $e$ be an arithmetic expression in variables $x_1, \dots, x_n$, computing the real function $f$, in which each variable occurs at most once, and let $I_1, \dots, I_n$ be [intervals](interval.md) whose endpoints lie in $\mathbb F$ and for which the [interval evaluation](interval-evaluation-of-an-expression.md) $E(I_1, \dots, I_n)$ is defined. Then

$$E(I_1, \dots, I_n) = \{f(x_1, \dots, x_n) : x_i \in I_i \text{ for } 1 \le i \le n\} .$$

So for such an expression and such intervals the natural interval extension gives the exact range of $f$ on the box $I_1 \times \dots \times I_n$, not only an enclosure of it. A variable that does not occur in $e$ changes neither side. If $\mathbb F$ contains no real number, no interval qualifies and the statement is vacuous.

## Depends on

- [Interval evaluation of an arithmetic expression](interval-evaluation-of-an-expression.md)
- [Interval](interval.md)

## Proof depends on

- [Interval arithmetic operations](interval-arithmetic-operations.md)
- [Interval evaluation encloses the range](interval-evaluation-encloses-the-range.md)

## Related topics

- [Dependency effect of interval evaluation](dependency-effect-of-interval-evaluation.md)

## Sources

- S. M. Rump, "Verification methods: Rigorous results using floating-point arithmetic", *Acta Numerica* 19 (2010), 287–449: Section 2, the set $\mathbb F$ of floating-point numbers (a finite subset of $\mathbb R \cup \{-\infty, +\infty\}$ containing $\infty$ and closed under negation); Section 5.1, real intervals and the interval operations (5.4); Section 8.1, Theorem 8.1 and the paragraph before it: if $f$ is evaluated by an arithmetic expression in which each variable occurs at most once, its interval extension $\mathbf F : \mathbb{IR}^n \to \mathbb{IR}$ equals the range $\{f(x_1, \dots, x_n) : x_i \in \mathbf X_i\}$ for all intervals $\mathbf X_1, \dots, \mathbf X_n$ with floating-point endpoints, because each interval operation returns its best possible result and no input interval occurs twice; the paragraph says that this neglects overestimation by directed rounding. Rump notes that the result was apparently known to Sunaga (1956) and was formulated by Moore (1966, p. 11). Author's corrected copy: <https://www.tuhh.de/ti3/paper/rump/Ru10.pdf>
- M. H. van Emden and B. Moa, "The fundamental theorems of interval analysis", technical report DCS-316-IR, arXiv:cs/0701141v2, 2009, Section 4, Theorem 2 (with Lemma 1 and Definitions 5, 10 and 11): for an expression in which each variable occurs only once, the function computed under a canonical set extension of an interpretation is the canonical set extension of the function the expression computes, so it maps arbitrary subsets of the domain, intervals of reals included, to their exact images. The report is not refereed. <https://arxiv.org/abs/cs/0701141>
