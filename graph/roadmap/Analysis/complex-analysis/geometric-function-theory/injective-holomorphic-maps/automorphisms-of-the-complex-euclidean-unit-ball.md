# Automorphisms of the complex Euclidean unit ball

Let $B=\{z\in\mathbb C^n:\|z\|_2<1\}$, $n\ge1$, with the Hermitian inner product linear in its first argument. Every biholomorphic map $F:B\to B$ has the form $F=Q\circ\Phi_a$, where $a=F^{-1}(0)$, $Q$ is a unitary matrix, and

$$\Phi_a(z)=\frac{a-P_a z-s_a(I-P_a)z}{1-\langle z,a\rangle},\qquad s_a=\sqrt{1-\|a\|_2^2}.$$

Here $I$ is the identity and $P_a z=(\langle z,a\rangle/\langle a,a\rangle)a$ for $a\ne0$. Set $P_0=0$, so $\Phi_0(z)=-z$.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md) and [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): the ball uses the norm from $\langle z,a\rangle=\sum_j z_j\overline{a_j}$, not the supremum norm.
- [Orthogonal projection](../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md): $P_a$ projects onto the complex line spanned by $a$, or onto the zero subspace if $a=0$.
- [Linear map](../../../../Algebra/modules/linear-map.md): unitarity means that the complex-linear map preserves the Hermitian inner product, equivalently $Q^*Q=I$.
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md) and [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): $F$ and its inverse are complex differentiable throughout $B$.

## Proof depends on

- [Orthogonal projection onto the line of a unit vector](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): for $a\ne0$ put $r=\|a\|_2$, $e=a/r$, and write $z=xe+y$ with $y$ orthogonal to $e$. In the convention above $x=\langle z,e\rangle$. The longitudinal and transverse components of $\Phi_a$ are $x'=(r-x)/(1-rx)$ and $y'=-s_a y/(1-rx)$. The denominator is nonzero in $B$. The identity $|1-rx|^2-|r-x|^2=(1-r^2)(1-|x|^2)$ gives $1-\|\Phi_a(z)\|_2^2=(1-r^2)(1-\|z\|_2^2)/|1-rx|^2>0$. Since $1-rx'=(1-r^2)/(1-rx)$, a second application restores both $x$ and $y$. Thus $\Phi_a$ is a holomorphic involution of the ball interchanging $0$ and $a$; for $a=0$ this holds directly.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) and [Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc](../schwarz-pick-lemma/schwarz-lemma.md): $G=F\circ\Phi_a$ fixes zero. For unit vectors $v,u$, the scalar disc map $t\mapsto\langle G(tv),u\rangle$ fixes zero, so its modulus is at most $|t|$. Choosing $u$ in the direction of $G(tv)$ when this vector is nonzero yields $\|G(tv)\|_2\le |t|$. Apply the same argument to $G^{-1}$ to get equality. Passing to the derivative at zero gives a norm-preserving complex-linear matrix $A=DG(0)$. It is unitary: testing norms of $e_j$, $e_j+e_k$ and $e_j+i e_k$ for distinct coordinate vectors shows that its columns are orthonormal.
- [The divided differences of a holomorphic function are holomorphic](../../cauchy-theory/zeros-isolated-singularities-and-laurent-series/isolated-singularities/differentiable-on-iterate-dslope.md) and [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-and-three-circles-theorems/maximum-modulus-principle.md): $H=A^{-1}\circ G$ has derivative $I$ at zero and also preserves norms. For unit $v$, the holomorphic function $h(t)=\langle H(tv),v\rangle$ satisfies $h(0)=0$, $h'(0)=1$ and $|h(t)|\le |t|$. Its quotient by $t$ extends with value one at zero, so the maximum principle gives $h(t)=t$. The projection of $H(tv)$ onto $v$ is therefore $tv$ and already has the full norm $|t|$. Its orthogonal component is zero. Hence $H$ is the identity, and $F=A\circ\Phi_a$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=39), v4.5 (December 9, 2026), §1.5. The classification is posed as an exercise in Exercise 1.5.4, printed p. 39, including the convention $P_0=0$. Corollary 1.5.2 on the same page gives linearity for origin-fixing biholomorphisms of bounded circular domains. The computation above verifies the ball involution and proves the origin-fixing case directly from the one-variable Schwarz lemma; see Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=86), v1.10 (November 5, 2026), Lemma 3.5.1, pp. 86–87.
