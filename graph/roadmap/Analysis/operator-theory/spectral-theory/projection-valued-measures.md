# Projection-valued measures on a Hilbert space

Let $(X,\Sigma)$ be a measurable space and let $H$ be a complex Hilbert space. A projection-valued measure on $(X,\Sigma)$ is a map $P:\Sigma\to B(H)$ such that each $P(E)$ is an orthogonal projection, $P(\varnothing)=0$, $P(X)=I$, and $P(E\cap F)=P(E)P(F)$. For every pairwise disjoint sequence $(E_n)$ in $\Sigma$ and every $x\in H$,

$$P\!\left(\bigcup_nE_n\right)x=\sum_nP(E_n)x$$

with convergence in the Hilbert norm. Thus the countable additivity is in the strong operator topology.

The space $H$ may be nonseparable or zero.

## Remarks

The following are background properties of a projection-valued measure, rather than part of the defining axioms.

For $x,y\in H$, the associated finite scalar measure is $\mu_{x,y}(E)=\langle x,P(E)y\rangle$, with inner product linear in the second argument. In particular $\mu_x=\mu_{x,x}$ is positive and $\mu_x(X)=\|x\|^2$.

## Depends on

- [Bounded Hilbert adjoints](../bounded-operators/operators-on-hilbert-space/adjoints-of-bounded-operators/hilbert-adjoint-operator.md)
- [Positive bounded operators](../bounded-operators/operators-on-hilbert-space/positive-operators-on-hilbert-spaces/positive-operator-hilbert.md)

## Sources

- John B. Conway, *A Course in Functional Analysis*, second edition, Graduate Texts in Mathematics 96, Springer, 1990, Chapter IX, §1, Definition 1.1 and Lemma 1.9: normalized spectral measures on an arbitrary measurable space, strong countable additivity, and finite scalar measures.

Conway's inner product is linear in the first variable. Writing $\langle u,v\rangle_2=\langle v,u\rangle_1$ translates his scalar measure $E_{g,h}(S)=\langle E(S)g,h\rangle_1$ into the convention here: $\mu_{x,y}(S)=\langle x,E(S)y\rangle_2=E_{y,x}(S)$.
