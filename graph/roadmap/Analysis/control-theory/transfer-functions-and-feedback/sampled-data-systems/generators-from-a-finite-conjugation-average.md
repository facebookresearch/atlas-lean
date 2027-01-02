# Generators from a finite conjugation average

Let $H$ be self-adjoint, possibly unbounded, on a nonzero complex Hilbert space $\mathcal H$. A known exposure length $T>0$ gives the map on all labeled bounded operators

$$\Phi_T^H(X)=\frac1T\int_0^T e^{itH}X e^{-itH}\,dt.$$

This is a weak operator integral over the **oriented window $[0,T]$**, not a single snapshot, a centered average or a long-time limit.

**What one window identifies.** Set $a=2\pi/T$. If $\sigma(H)$ is not contained in a translate of $a\mathbb Z$, then $\Phi_T^K=\Phi_T^H$ on the same labeled space exactly when $K=H+cI$ for a real $c$, with $D(K)=D(H)$. No discrete-spectrum hypothesis is imposed. If $\sigma(H)\subset b+a\mathbb Z$, write $P_j$ for the whole eigenspaces' orthogonal projections, indexed by the distinct levels of $H$. The map then keeps exactly the diagonal blocks: $X\mapsto\sum_j P_jXP_j$, with strong convergence. The entire set of compatible generators is

$$K=\sum_j(c+a k_j)P_j,\qquad c\in\mathbb R,\quad k_j\in\mathbb Z\ \text{pairwise distinct}.$$

The domain is $\{x:\sum_j|c+a k_j|^2\|P_jx\|^2<\infty\}$; thus in this case even the domain may change. Multiplicity gives no permission to split a block. Two windows $T,S>0$ with $S/T$ irrational identify every $H$ up to the same scalar ambiguity. For a rational ratio this universal conclusion fails already in dimension two.

**Sharp stability off the zeros.** Write $m_T(0)=1$ and $m_T(s)=(e^{iTs}-1)/(iTs)$ for $s\ne0$. For bounded self-adjoint $H,K$, assume $|m_T(x-y)|\ge\eta>0$ whenever $x,y\in\sigma(H)$, and likewise whenever $x,y\in\sigma(K)$. No commutation between $H$ and $K$ is required. Measure map errors in the induced operator norm on the Hilbert–Schmidt class $S_2(\mathcal H)$, with inner product $\operatorname{tr}(X^*Y)$. Then

$$\inf_{c\in\mathbb R}\|H-K-cI\|\le\frac{1}{T\eta^2}\,\|\Phi_T^H-\Phi_T^K\|_{2\to2}.$$

Without further spectral bounds neither the universal constant one nor the exponent two of the reciprocal margin can be improved.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Hilbert–Schmidt operators](../../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/README.md)
- [The trace-class ideal and its basis-independent cyclic trace](../../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md)

## Proof depends on

- [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md)
- [Spectral values of a normal operator are approximate eigenvalues](../../../operator-theory/spectral-theory/approximate-point-spectrum/is-approximate-eigenvalue-of-mem-spectru.md)

## Expansion

A good expansion links these prerequisites:

- The Hilbert–Schmidt class $S_2(\mathcal H)$ on an arbitrary complex Hilbert space, with inner product $\operatorname{tr}(X^*Y)$, the bounds $\|AX\|_2,\|XA\|_2\le\|A\|\,\|X\|_2$ and the norm $\|u\|\,\|v\|$ of a rank-one operator (no page yet; the Hilbert–Schmidt pages above work on $\ell^2(\mathbb N)$).
- A bounded operator commuting with $e^{-itA}$ for all real $t$ commutes with every bounded Borel function of the self-adjoint operator $A$ (Teschl, §4.2, Lemmas 4.5 and 4.9, printed pp. 136–137; the spectral-projection form is Problem 4.4, printed p. 138) (no page yet).
- A projection is fixed by $\Phi_T^H$ exactly when it commutes with every $e^{itH}$ (no page yet).
- The spectrum of a difference of two commuting bounded self-adjoint operators lies in the set of differences of their spectral values (no page yet).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=165), AMS Graduate Studies in Mathematics 157 (2014), §5.2, (5.21), printed p. 153, for Heisenberg conjugation; §5.1, Theorem 5.1(i), printed pp. 145–146, for the forward strongly continuous unitary group.

The main result is derived here.
