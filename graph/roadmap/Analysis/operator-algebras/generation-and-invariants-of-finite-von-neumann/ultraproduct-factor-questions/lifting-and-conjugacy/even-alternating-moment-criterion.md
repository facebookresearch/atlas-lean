# Even alternating moment criterion

**Lemma (Patchell and Shiner, Lemma 2.2(2)).** Let $(M,\tau)$ be a tracial von Neumann algebra and $k$ a positive integer. Let $X,Y\subseteq M$ be finite sets of self-adjoint elements with trace zero. Assume that each of the complex linear spans of $X\cup\{1\}$ and $Y\cup\{1\}$ is a subalgebra of $M$. Suppose that

$$
\tau(x_1y_1\cdots x_ry_r)=0
$$

for every $1\le r\le k$ and every choice of $x_1,\ldots,x_r\in X$ and $y_1,\ldots,y_r\in Y$. Then $X$ and $Y$ are $k$-independent: the same trace vanishes for all these choices with the additional allowance that $y_r$ may be $1$ and, when $r\ge 2$, $x_1$ may be $1$.

The span hypothesis puts each centered product $xx'-\tau(xx')1$, for $x,x'\in X$, in the span of $X$, and likewise for $Y$. If both allowed end letters are replaced by $1$, the remaining word is even and a cyclic rotation puts it in the form covered by the hypothesis. If just one end letter is replaced, the remaining word is odd and its two end letters come from the same set. For a word of one letter the trace is zero by centering. For a longer odd word, use traciality to bring the end letters together and split their product into its centered and scalar parts. The centered part gives an even alternating word whose trace vanishes by multilinearity and the hypothesis, rotating cyclically to start on the $X$ side if needed. The scalar part multiplies the trace of a shorter odd alternating word, which vanishes by induction on length. This is the traciality argument of Lemma 2.2(1)–(2) (§2, pp. 3–4).

## Depends on

- [Finite-order independence and lifting unitaries](../independence-and-lifting-conventions.md)

## Sources

- G. Patchell and A. Shiner, [Lifting for $N$-independent sets in $\mathrm{II}_1$ factors](https://arxiv.org/abs/2609.10087v1), Definition 2.1 (§2, p. 2) and Lemma 2.2(1)–(2) (§2, pp. 3–4).
