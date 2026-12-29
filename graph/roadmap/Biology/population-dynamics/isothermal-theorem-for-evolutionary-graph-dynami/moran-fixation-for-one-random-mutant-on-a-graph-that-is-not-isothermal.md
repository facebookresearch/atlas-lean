# Moran fixation for one random mutant on a graph that is not isothermal

Let $W$ be the irreducible matrix on three vertices with the rows $(0,\tfrac14,\tfrac34)$, $(\tfrac14,0,\tfrac34)$ and $(\tfrac12,\tfrac12,0)$. Its column sums are $\tfrac34$, $\tfrac34$ and $\tfrac32$, so it is not doubly stochastic. For $r>0$ put $D=r^2+r+1$. The solution $\varphi$ of the [absorption equations](is-fixation-function.md) of $W$ with fitness $r$ has the values

$$
\varphi(\{1\})=\varphi(\{2\})=\frac{r^2(4r+5)}{4(r+1)D},\qquad \varphi(\{3\})=\frac{r^2(2r+1)}{2(r+1)D},
$$

$$
\varphi(\{1,2\})=\frac{r(2r^2+4r+3)}{2(r+1)D},\qquad \varphi(\{1,3\})=\varphi(\{2,3\})=\frac{r(2r+1)(2r+3)}{4(r+1)D}.
$$

A mutant at a uniformly random vertex has the fixation probability $r^2/D$, which is the [Moran fixation probability](../../population-genetics/moran-model/moran-fixation.md) of a single mutant among three individuals, for every $r>0$. The fixation probabilities from the vertices $1$ and $3$ are different for every $r>0$.

So the converse of the [isothermal theorem for one random mutant](average-fixation-eq-moran-fixation.md) fails, even when its conclusion is assumed for all $r$ at once.

## Depends on

- [Is Fixation Function](is-fixation-function.md)
- [Fixation probability of the Moran process](../../population-genetics/moran-model/moran-fixation.md)
- [Isothermal theorem, "if" direction](average-fixation-eq-moran-fixation.md), whose converse is considered

## Proof depends on

- [Fixation probabilities on a graph with a global source](fixation-probabilities-on-a-graph-with-a-global-source.md)

## Expansion

A good expansion checks the four absorption equations that remain after the exchange of the vertices $1$ and $2$.

## Sources

- A. Galanis, A. Göbel, L. A. Goldberg, J. Lapinskas and D. Richerby, *Amplifiers for the Moran process*, *Journal of the ACM* 64 (2017), Article 5, <https://arxiv.org/abs/1512.05632>, Section 8, Proposition 12, Figure 4 and the solution of the absorption equations after the proposition, for this matrix, the values of $\varphi$ at the sets with one vertex, their mean and the failure of the converse (not read; unverified).
- The values at the sets with two vertices and the proof given with this page are derived here.
