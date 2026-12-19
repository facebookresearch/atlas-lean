# Automorphisms of the unit polydisc

Let $n\ge1$, let $D=\{w\in\mathbb C:|w|<1\}$, and let $F:D^n\to D^n$ be biholomorphic. There are a point $a\in D^n$, constants $\lambda_1,\ldots,\lambda_n$ of modulus one and a permutation $\sigma$ of $\{1,\ldots,n\}$ such that

$$F(z)_{\sigma(j)}=\lambda_j\frac{z_j-a_j}{1-\overline{a_j}z_j}\qquad(z\in D^n,\ 1\le j\le n).$$

Thus each output uses just one input coordinate, and the assignment of coordinates is independent of $z$.

## Depends on

- [Open unit disc](../riemann-mapping-theorem/unit-disk.md): the polydisc is the product of $n$ such discs, or equivalently $\|z\|_\infty=\max_j|z_j|<1$.
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md) and [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): $F$ and its inverse are complex differentiable throughout the polydisc. The permutation in the formula is a bijection of the coordinate indices.

## Proof depends on

- [Automorphisms of the open unit disc](../unit-disc-automorphisms.md): choose $a=F^{-1}(0)$ and let $T_a$ apply $(w-a_j)/(1-\overline{a_j}w)$ in coordinate $j$. These disc automorphisms and their inverses act coordinate by coordinate, so $G=F\circ T_a^{-1}$ is a polydisc automorphism fixing zero.
- [Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc](../schwarz-pick-lemma/schwarz-lemma.md): if $\|v\|_\infty=1$, apply the lemma to $t\mapsto G_i(tv)$ for each output $i$. This gives $\|G(z)\|_\infty\le\|z\|_\infty$ by taking $v=z/\|z\|_\infty$ for $z\ne0$. Applying it to $G^{-1}$ gives the reverse inequality. Setting $z=tv$ and passing to the derivative at zero shows that $A=DG(0)$ preserves the supremum norm.
- [Linear map](../../../../Algebra/modules/linear-map.md): every row of $A$ has sum of absolute values at most one: choose a vector of unit-modulus entries whose phases make the terms in that row nonnegative real. Yet for each coordinate vector $e_j$ one has $\|Ae_j\|_\infty=1$, so column $j$ has an entry of modulus one. The rest of its row must vanish. Distinct columns use distinct rows; since $A$ is square these are all its rows. Thus $A$ permutes coordinates and multiplies them by unimodular constants.
- [The divided differences of a holomorphic function are holomorphic](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/differentiable-on-iterate-dslope.md) and [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md): $H=A^{-1}\circ G$ fixes zero and has derivative the identity there. For fixed $j$, take $v_j=1$ and $|v_i|<1$ for $i\ne j$. The scalar function $h(t)=H_j(tv)$ fixes zero and has $h'(0)=1$. Schwarz's lemma bounds $|h(t)/t|$ by one; the quotient extends holomorphically with value one at zero. The maximum principle gives $h(t)=t$ on $D$.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): taking $t=z_j$ and $v=z/z_j$ gives $H_j(z)=z_j$ on the nonempty open set where $z_j\ne0$ and $|z_i|<|z_j|$ for all $i\ne j$. This equality holds on the whole connected polydisc for every $j$. It follows that $G=A$ on $D^n$ and $F=A\circ T_a$, as claimed.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=39), v4.5 (December 9, 2026), §1.5. The classification is posed as an exercise in Exercise 1.5.3, printed p. 39. Corollary 1.5.2 on that page gives linearity of origin-fixing biholomorphisms between bounded circular domains. The argument above verifies the exercise directly using the one-variable Schwarz lemma; see Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=86), v1.10 (November 5, 2026), §3.5, Lemma 3.5.1, pp. 86–87, and Proposition 3.5.2, p. 88, for the disc automorphisms.
