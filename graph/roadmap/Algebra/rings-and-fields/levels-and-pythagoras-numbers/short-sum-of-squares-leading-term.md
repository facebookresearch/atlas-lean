# The leading term of a short sum of squares

Let $k$ be a field of characteristic different from $2$, let $m\geq 1$ be an integer with $m\leq s(k)$, where $s(k)$ is the level of $k$, and let $f\in k((t))$ be nonzero. If $f$ is a sum of $m$ squares in $k((t))$, then $v_t(f)$ is even and the leading coefficient of $f$ is a sum of $m$ squares in $k$. Zero summands are allowed. If $k$ is formally real, the condition $m\leq s(k)$ holds for every finite $m$.

## Depends on

- [Field](../field.md)
- [Level of a field or ring](level.md)
- [Finite sums of squares](../sums-of-squares-and-orderable-fields/sum-of-squares.md)
- [The leading term of a Laurent series](laurent-leading-term.md)

## Proof depends on

- [Levels and Pythagoras numbers of a valuation ring](valuation-rings.md)

## Proof

Put $q=\lfloor v_t(f)/2\rfloor$ and $g=t^{-2q}f$. Then $g\in k[[t]]$ has order $0$ or $1$ and is a sum of $m$ squares over $k((t))$. The representation theorem for valuation rings gives $g=\sum_{i=1}^m y_i^2$ with all $y_i\in k[[t]]$: the form that is the sum of $m$ squares is regular because $2$ is a unit.

If $g$ had order $1$, reducing modulo $t$ would give $\sum_{i=1}^m y_i(0)^2=0$. Any nonzero $y_i(0)$ in this relation would express $-1$ as a sum of $m-1$ squares after dividing by its square. This is impossible for $m\leq s(k)$; for $m=1$ the resulting empty sum is $0$, not $-1$. Hence all the $y_i$ would be divisible by $t$, forcing $t^2$ to divide $g$. This contradicts order $1$. Thus $v_t(g)=0$, so $v_t(f)=2q$, and reducing the representation of $g$ modulo $t$ gives the claimed representation of the leading coefficient.

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258. In arXiv:1303.1005v2, (2.2)(4), p. 4, gives the integral representation theorem. The proof of Proposition 3.3, p. 6, applies reduction modulo the uniformizer to rule out representing it by $s(k)$ squares; the proof of Lemma 5.2, pp. 13–14, explicitly uses the no-cancellation condition at lengths $m\leq s(k)$.
