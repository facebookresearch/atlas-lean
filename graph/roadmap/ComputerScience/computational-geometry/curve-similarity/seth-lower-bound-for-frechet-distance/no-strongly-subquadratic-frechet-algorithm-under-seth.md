# No strongly subquadratic Fréchet algorithm under the strong exponential time hypothesis

Assume the following weaker variant of the [strong exponential time hypothesis](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md), which that hypothesis implies: for no $\delta \gt 0$ does an algorithm decide the satisfiability of CNF formulas on the variables $x_1, \dots, x_N$ with $M$ clauses, each of the form $\bigvee_{i \in I} x_i \vee \bigvee_{i \in J} \neg x_i$ with $I, J \subseteq \{1, \dots, N\}$, in time $(2 - \delta)^N \cdot \mathrm{poly}(N, M)$. Algorithms are deterministic, on the [word-RAM](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md) with words of $O(\log s)$ bits for inputs of size $s$. A polygonal curve in the plane is given by the sequence $p = (p_1, \dots, p_n)$ of its vertices, with rational coordinates, and $\pi_p : [0, 1] \to \mathbb R^2$ is the curve with $\pi_p((i - 1)/(n - 1)) = p_i$ for $i = 1, \dots, n$, affine between consecutive such times (the constant curve at $p_1$ when $n = 1$).

**Theorem (Bringmann).** Under this assumption, let $D = d_F(\pi_p, \pi_q)$ be the [Fréchet distance](../frechet-distance-of-curves.md) of the curves of two such sequences $p$ and $q$. For no $\delta \gt 0$ is there an algorithm that, given $p$ and $q$ of at most $n$ points each, decides in time $O(n^{2 - \delta})$ whether $D \le 1$, nor one that returns in time $O(n^{2 - \delta})$ a rational number $A$ with $D \le A \le 1.001 \cdot D$. The same holds for $D = d_{dF}(p, q)$, the [discrete Fréchet distance with simultaneous steps](discrete-frechet-distance-with-simultaneous-steps.md).

## Remarks

The source's claims beyond the statement above. The source extends the result to curves with $n$ and $m \le n$ vertices, excluding $1.001$-approximations in time $O((nm)^{1 - \delta})$ (Theorem 1.2), to $c$-packed curves (§2, p. 6), excluding $1.001$-approximations in time $O((cn)^{1 - \delta})$ (Theorem 1.3), and, in dimension at least $5$, to $(1 + \varepsilon)$-approximations on $c$-packed curves in time $O(\min\{cn/\sqrt{\varepsilon}, n^2\}^{1 - \delta})$ for small $\varepsilon$ (Theorem 1.4), each under the same assumption and for any polynomial restriction of the parameters in the source's sense (§1, p. 4). It omits the details of the proof of Theorem 1.4 (§4.2, p. 17), and of its continuous case (§4.2, p. 18). It states, without proof, that Theorems 1.1, 1.3 and 1.4 hold already under the weaker hypothesis that the [orthogonal vectors problem](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-3sum-apsp-and-orthogonal-vectors-hypotheses.md) has no strongly subquadratic algorithm (§1, p. 5).

## Depends on

- [Fréchet distance of curves](../frechet-distance-of-curves.md)
- [Discrete Fréchet distance with simultaneous steps](discrete-frechet-distance-with-simultaneous-steps.md)
- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)
- [The word-RAM model](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [CNF-SAT reduces to the Fréchet distance with a constant gap](cnf-sat-reduces-to-the-frechet-distance-with-a-gap.md)

## Sources

- K. Bringmann, *Why walking the dog takes time: Fréchet distance has no strongly subquadratic algorithms unless SETH fails*, in *2014 IEEE 55th Annual Symposium on Foundations of Computer Science (FOCS 2014)*, pp. 661–670, doi:10.1109/FOCS.2014.76 (not read; unverified), read in arXiv:1404.1448v2, the same author's text under the same title, whose page numbers are used: Theorem 1.1 and the hypothesis SETH′ (§1, p. 3); Theorems 1.2 to 1.4 and polynomial restrictions (§1, p. 4); the remark on orthogonal vectors (§1, p. 5); the Fréchet distances and $c$-packed curves (§2, p. 6); the hypothesis on CNF-SAT (§2, pp. 6–7); the proof of Theorem 1.1 (§3.1, p. 9, and §3.2, pp. 10–11); the omitted details of Theorem 1.4 (§4.2, pp. 17–18). Conventions: the source defines the Fréchet distance through continuous non-decreasing surjective traversals (§2, p. 6). <https://arxiv.org/abs/1404.1448v2>
