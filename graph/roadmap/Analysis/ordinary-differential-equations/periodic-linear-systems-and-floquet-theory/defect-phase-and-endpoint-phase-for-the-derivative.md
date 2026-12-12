# From the defect phase to the quasiperiodic boundary phase of an interval derivative

Put $L=2\pi$. On complex $L^2(0,L)$ take $A_0u=-iu'$ with domain $H^1_0(0,L)$. Its self-adjoint extensions act by the same derivative. Write $v_+(x)=e^{L-x}$ and $v_-(x)=e^x$ for equal-norm generators of $\ker(A_0^*-i)$ and $\ker(A_0^*+i)$, respectively. If the unitary defect map sends $v_+$ to $\zeta v_-$, $|\zeta|=1$, then the corresponding extension has domain

$$
 H^1_0(0,L)+\operatorname{span}\{v_+-\zeta v_-\}
 =\{u\in H^1(0,L):u(L)=\eta u(0)\},\qquad
 \eta=\frac{1-e^L\zeta}{e^L-\zeta}.
$$

Every self-adjoint extension occurs once. The phase in the Cayley parametrization is $\zeta$; the phase relating the endpoint traces is $\eta$. They need not be the same.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the two defect spaces are the indicated kernels of shifts of the Hilbert-space adjoint. A self-adjoint extension agrees with $A_0$ on its original domain and equals its own adjoint, including the domain.
- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../partial-differential-equations/weak-solutions-of-elliptic-equations/weak-h10.md): rescale the interval and apply the one-dimensional primitive description to both real and imaginary parts. $H^1_0$ imposes zero traces at both ends; $H^1$ alone does not.
- [Cayley transform of an operator](../../operator-theory/spectral-theory/cayley-transform/cayley-transform.md): use the convention $(A-iI)(A+iI)^{-1}$. For the minimal unbounded symmetric derivative the inverse here is on the range of $A_0+iI$; a self-adjoint extension gives a unitary on the full Hilbert space.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): testing the adjoint relation on smooth interior tests shows that the weak derivative is square integrable. Conversely integration by parts with the zero endpoint traces gives $D(A_0^*)=H^1(0,L)$ and $A_0^*u=-iu^\prime$. Thus the two defect equations reduce to $u^\prime=-u$ and $u^\prime=u$. The stated generators have equal norm by reflection of the interval, so their unitary identifications are exactly the unit phases.
- [Extending a densely defined operator shrinks its adjoint](../../operator-theory/symmetric-and-closed-unbounded-operators/adjoint-reverses-inclusion.md): any self-adjoint extension lies between $A_0$ and $A_0^*$. Its domain corresponds under $u\mapsto(u(0),u(L))$ to a subspace of $\mathbb C^2$: the trace map is onto by affine interpolation and has kernel $H^1_0$. The adjoint corresponds, by integration by parts, to orthogonality for the nondegenerate boundary form $\bar a c-\bar b d$ on trace pairs $(a,b),(c,d)$. A subspace equal to its boundary-form orthogonal complement is a line, and the diagonal pairing of its generator must vanish. Thus its elements have $b=\eta a$, $|\eta|=1$. Conversely every such line equals its boundary-form orthogonal complement.
- [Global existence and uniqueness for homogeneous linear ODEs](../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): the vector $w=v_+-\zeta v_-$ has endpoint values $e^L-\zeta$ and $1-\zeta e^L$. The first cannot vanish. Subtracting a multiple of $w$ therefore reduces any function with this endpoint ratio to zero traces. On that extension $(A+iI)w=2iv_+$ and $(A-iI)w=2i\zeta v_-$, which directly verifies the stated Cayley phase. The fractional map takes the unit circle to itself since numerator and denominator have the same modulus there. Applying the same map twice gives back its input, hence it misses no endpoint phase.

## Expansion

Attach the unbounded Cayley-extension domain theorem used in Teschl, §2.6, Theorem 2.27 and (2.106)–(2.107), p. 92, identifying unitary maps between the defect spaces with self-adjoint extension domains.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=105), AMS Graduate Studies in Mathematics 157 (2014), §2.6, example after Theorem 2.27, (2.109)–(2.113), printed p. 93, using the defect-space domain formula (2.104)–(2.107), pp. 91–92, and §2.2, (2.29)–(2.35), pp. 69–70, for the minimal and maximal interval derivatives. The phases and equal-norm bases follow the printed example.
