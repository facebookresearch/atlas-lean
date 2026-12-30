# The Pythagoras number of a one-variable Laurent series field

Let $k$ be a field of characteristic different from $2$, and let $k((t))$ be the fraction field of the formal power series ring $k[[t]]$. Write $s(k)$ for the level of $k$ and $p(k)$ for its Pythagoras number, with $\infty$ allowed for either invariant. Then

$$p(k((t)))=\begin{cases}
p(k), & s(k)=\infty\quad\text{($k$ formally real)},\\
s(k)+1, & s(k)<\infty\quad\text{($k$ nonreal)}.
\end{cases}$$

## Depends on

- [Field](../field.md)
- [Level of a field or ring](level.md)
- [Pythagoras number of a field or ring](pythagoras-number.md)

## Proof depends on

- [The leading term of a Laurent series](laurent-leading-term.md)
- [The leading term of a short sum of squares](short-sum-of-squares-leading-term.md)
- [Power series with constant term one have a unique square root with constant term one](power-series-principal-unit-square-root.md)

## Proof

Suppose first that $k$ is formally real. If $p(k((t)))$ is finite, apply the leading-term lemma to a representation of any nonzero constant that is a sum of squares in $k$. Its leading coefficient is the constant itself, so it is a sum of at most $p(k((t)))$ squares in $k$. The zero constant is already a square. Thus $p(k)\leq p(k((t)))$, including when $p(k)$ is infinite.

For the reverse inequality it suffices to consider $r=p(k)<\infty$. Let $f$ be a nonzero sum of squares in $k((t))$. The leading-term lemma gives an even order $2d$, with $d\in\mathbb Z$, and a leading coefficient $c\in k^\times$ that is a sum of squares in $k$. The series $f/(ct^{2d})$ has constant term $1$, so it is a square $b^2$ in $k[[t]]$. Write $c=\sum_{i=1}^r c_i^2$ with $c_i\in k$. Then $f=\sum_{i=1}^r(t^d b c_i)^2$. The zero series is represented by taking all summands zero.

Now suppose $s=s(k)<\infty$ and choose $b_1,\ldots,b_s\in k$ with $-1=\sum_{i=1}^s b_i^2$. For each $a\in k((t))$,

$$a=\left(\frac{a+1}{2}\right)^2+\sum_{i=1}^s\left(b_i\frac{a-1}{2}\right)^2.$$

In particular, $t$ is a sum of $s+1$ squares. Its order is $1$, so the leading-term lemma rules out a representation by $s$ or fewer squares. Therefore $p(k((t)))=s+1$.

## Related results

- [Level is unchanged in four one-variable constructions](one-variable-level.md)
- [The Pythagoras number after adjoining one rational variable](rational-functions.md)

## Sources

- Yong Hu, [*The Pythagoras number and the u-invariant of Laurent series fields in several variables*](https://arxiv.org/pdf/1303.1005v2), *Journal of Algebra* **426** (2015), 243–258. In arXiv:1303.1005v2, (2.1)–(2.3), pp. 3–4, define the invariants and combine the two cases into the modified invariant; Proposition 3.1 and (3.2), p. 5, give the one-variable equality. The proof of Proposition 3.3, p. 6, exhibits the odd-order obstruction used in the nonreal case.
