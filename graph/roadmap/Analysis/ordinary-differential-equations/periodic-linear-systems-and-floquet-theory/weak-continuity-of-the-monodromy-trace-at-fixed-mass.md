# At fixed period and positive mass, the trace of the monodromy of $y''=qy$ is continuous under weak convergence of the potential measures on the circle

Fix $L>0$ and $M>0$, and call a potential *admissible* if it is a nonnegative $L$-periodic locally integrable function with $\int_0^Lq=M$; for such $q$ let $A_q$ and $D(q)=\operatorname{tr}A_q$ be as for $y''=qy$, with locally absolutely continuous $y$ and $y'$. Weak convergence of finite measures on the circle means convergence of the integrals of every continuous function on the circle. For $k\ge1$ and points $x_1,\dots,x_k$ of the circle $\mathbb R/L\mathbb Z$, let $P_k(x_1,\dots,x_k)$ be the product of the lengths of the $k$ arcs into which the points cut the circle, with $P_k=0$ when two points coincide; thus $P_1=L$ and $P_2(x,y)=d(x,y)(L-d(x,y))$, where $d(x,y)=\min_{j\in\mathbb Z}|x-y+jL|$. For a finite positive measure $\nu$ on the circle put

$$
\Phi(\nu)=2+\sum_{k\ge1}\frac1{k!}\int P_k\,d\nu^{\otimes k}.
$$

**Lemma.** On positive measures of mass $M$ the series converges, each term $\nu\mapsto\int P_k\,d\nu^{\otimes k}$ and $\Phi$ are continuous for weak convergence, and $D(q)=\Phi(q\,dx)$ for every admissible $q$. Consequently, if admissible $q_n$ and $q$ satisfy $q_n\,dx\to q\,dx$ weakly, then $D(q_n)\to D(q)$.

## Depends on

- [Floquet monodromy matrix and discriminant of a one-dimensional periodic Schrödinger equation](../../../Physics/quantum-mechanics/electronic-models-in-solids/bloch-and-floquet-band-theory/periodic-schrodinger-floquet-monodromy.md), with $a=L$, $E=0$, $V=q$ and $\hbar^2/(2m)=1$, for the matrix $A_q$ and its trace.
- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md), rescaled to length $L$.

## Proof depends on

- [For a nonnegative periodic locally integrable potential, the trace of the monodromy of $y''=qy$ is $2$ plus the series of integrals of products of circle arc lengths](arc-length-series-for-the-trace-of-the-monodromy.md), for the trace series and the continuity and bound of $P_k$.
- [Stone–Weierstrass theorem for star subalgebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md), with real scalars, for uniform density of a unital point-separating real subalgebra of continuous functions on a compact space.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md), for uniform convergence of the series of terms.
- [Uniform limits of continuous functions are continuous](../../../Topology/uniform-spaces/uniform-limit-theorem.md), for continuity of the uniform limit $\Phi$.
- The integral of a product $f_1(x_1)\cdots f_k(x_k)$ against a product measure is the product of the integrals (plain text; Mathlib, `MeasureTheory.integral_prod_mul`).

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
