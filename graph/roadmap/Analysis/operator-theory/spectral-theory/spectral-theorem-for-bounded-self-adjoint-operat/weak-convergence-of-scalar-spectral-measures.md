# Weak convergence of scalar spectral measures under strong resolvent convergence

Let $A_n,A$ be self-adjoint operators on the same separable complex Hilbert space $H$. Assume $(A_n-iI)^{-1}x\to(A-iI)^{-1}x$ in norm for every $x\in H$. For a fixed $v\in H$ let $\mu_{T,v}(E)=\|P_T(E)v\|^2$, where $P_T$ is the spectral measure of $T$. Then for every bounded continuous $f:\mathbb R\to\mathbb C$,

$$\lim_{n\to\infty}\int f\,d\mu_{A_n,v}=\int f\,d\mu_{A,v}.$$

No limit of $f$ at infinity is required.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Projection-valued measures on a Hilbert space](../spectral-measures-and-integrals/projection-valued-measures.md): the scalar measures are positive and all have the same finite mass $M=\|v\|^2$.
- [Strong resolvent convergence on subspaces](../spectrum-of-self-adjoint-operators/spectral-projections-at-continuity-points/strong-resolvent-convergence-on-subspaces.md), used here in the case $H_n=H$.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): in a multiplication model with real coordinate $a$, the resolvent at $i$ is the bounded multiplier $(a-i)^{-1}$, with range in the operator domain since $a/(a-i)$ is bounded. Write $w(t)=(t+i)/(t-i)$ and $U_T=I+2i(T-iI)^{-1}$. This is multiplication by $w(a)$ and hence unitary. The hypothesis gives $U_{A_n}\to U_A$ strongly. The adjoints also converge strongly since $U_{A_n}^*-U_A^*=U_{A_n}^*(U_A-U_{A_n})U_A^*$ and the first factor has norm at most one.
- [Stone–Weierstrass theorem for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): $w$ identifies the one-point compactification of the real line with the unit circle, sending infinity to one (the inverse off one is $i(w+1)/(w-1)$). Polynomials in $w,\bar w$ contain constants, separate points and are closed under conjugation, hence uniformly approximate continuous functions on this compactification. Each corresponding operator polynomial converges strongly: in a product use $(S_nT_n-ST)x=S_n(T_n-T)x+(S_n-S)Tx$ and the uniform bounds on the factors. In the multiplication model a uniform scalar error bounds the operator norm error. This gives strong convergence for tests continuous with a common limit at both ends, in particular for compactly supported continuous tests.
- [Spectral integration against a projection-valued measure](../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): taking the quadratic coefficient at $v$ yields convergence of integrals for compactly supported continuous tests. For any $\varepsilon>0$ choose continuous compactly supported $0\le\chi\le1$ equal to one on a large interval such that $M-\int\chi\,d\mu_{A,v}<\varepsilon$; this is possible by finiteness. Since the masses agree and the integrals of $\chi$ converge, $\int(1-\chi)\,d\mu_{A_n,v}<2\varepsilon$ eventually. Now $f\chi$ is a compactly supported continuous test and the discarded integrals have moduli bounded by $2\varepsilon\|f\|_\infty$ and $\varepsilon\|f\|_\infty$, respectively. Let $\varepsilon\downarrow0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=195), AMS Graduate Studies in Mathematics 157 (2014), §6.6, Problem 6.21, (6.58), printed p. 183. Weak convergence for bounded continuous tests is posed as an exercise in Problem 6.21. Theorem 6.31, pp. 179–180, gives the continuous-calculus background. The proof here uses the bounded unitary coordinate and then controls the discarded scalar mass.
