# Second derivatives of an implicit function

Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $n\ge1$, let $U\subseteq\mathbb K^n\times\mathbb K$ be open, and let $F:U\to\mathbb K$ be twice continuously differentiable. Let $(a,b)\in U$ with $F(a,b)=0$ and $\partial_yF(a,b)\ne0$, where $y$ is the last coordinate, and let $g$ be a twice continuously differentiable function on a neighbourhood of $a$ with $g(a)=b$ and $F(x,g(x))=0$ there. The node covers the second partial derivatives $\partial_i\partial_jg(a)$, $1\le i,j\le n$, which differentiating $F(x,g(x))=0$ twice determines through the partial derivatives of $F$ of order at most two at $(a,b)$.

## Expansion


- A good expansion cites a settled source that states $\partial_i\partial_jg(a)$ in terms of the partial derivatives of $F$ at $(a,b)$, and states that formula here.

The [first-derivative formula for an implicit graph](cramers-rule-for-first-derivatives-of-an-implicit-graph.md) gives the first differentiation step in the complex analytic setting. The [Hessian of the logarithmic phase at a smooth critical point](../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/diagonals-amoebas-and-minimal-points/effective-critical-and-minimal-points/explicit-hessian-at-a-smooth-critical-point.md) gives an explicit formula for a transformation of the implicit function. What remains is a settled source that states the second partial derivatives of $g$ itself in terms of those of $F$ under the hypotheses above.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), §8.4.1, the paragraph before Lemma 8.22 and Exercise 8.4, printed p. 256. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
