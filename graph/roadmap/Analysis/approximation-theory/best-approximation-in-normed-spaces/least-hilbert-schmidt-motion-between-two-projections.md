# Least Hilbert–Schmidt motion between two projections

Let $P,Q$ be orthogonal projections on a separable complex Hilbert space $H$, with $P-Q$ Hilbert–Schmidt. Among unitaries $U$ carrying the first projection to the second, $UPU^*=Q$, measure the motion by $\|U-I\|_2$, the Hilbert–Schmidt distance to the identity. Put

$$
 D_+=PH\cap\ker Q,\qquad D_-=QH\cap\ker P,\qquad
 X=QP+(I-Q)(I-P),\qquad C=|X|=\sqrt{I-(P-Q)^2}.
$$

Let $W$ be the polar partial isometry of $X$, zero on $\ker X$. **A finite-cost implementing unitary exists if and only if $\dim D_+=\dim D_-$.** Both dimensions are finite. When they agree, the minimum squared cost is

$$
 d_2^2=2\operatorname{tr}(I-C),\qquad
 \|P-Q\|_2^2\le d_2^2\le 2\|P-Q\|_2^2.
$$

Every finite-cost implementer satisfies the exact excess-cost identity

$$
 \|U-I\|_2^2-d_2^2=\|(U-W)C^{1/2}\|_2^2.
$$

Every minimizer equals $W$ on $(D_+\oplus D_-)^\perp$. On $D_+\oplus D_-$ it is determined by two independent arbitrary unitaries $D_+\to D_-$ and $D_-\to D_+$. In particular the minimizer is unique exactly when both defect spaces vanish. If the dimensions differ, the obstruction concerns **finite cost**: other implementing unitaries may still exist.

## Depends on

- [Orthogonal projection](../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)
- [Squared Hilbert–Schmidt norm in a family](../../operator-theory/compact-and-fredholm/hilbert-schmidt-operators/hs-norm-sq-2.md)
- [Polar decomposition of a closed densely defined operator](../../operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md)
- [Trace-class operators on an arbitrary Hilbert space](../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-operators.md)

## Proof depends on

- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md)
- [Finite-rank perturbation preserves the Fredholm index](../../operator-theory/compact-and-fredholm/homotopy-invariance-of-the-fredholm-index/index-add-has-finite-range.md)
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

A good expansion links:

- A page stating that $X^*X=XX^*=I-(P-Q)^2$ and that $(P-Q)^2$ commutes with $P$.
- A page stating that $\ker X=D_+\oplus D_-$ and that this space is the kernel of $I-(P-Q)^2$, hence finite-dimensional when $P-Q$ is compact.
- A page stating that $W$ maps $(D_+\oplus D_-)^\perp$ unitarily onto itself and satisfies $WP=QW$.
- A page stating that every implementing unitary $U$ satisfies $\|U-I\|_2^2=2\operatorname{tr}(I-C)+\|(U-W)C^{1/2}\|_2^2$ in $[0,\infty]$.
- A page stating that $\tfrac12\|P-Q\|_2^2\le\operatorname{tr}(I-C)\le\|P-Q\|_2^2$.
- A page stating that $\dim\ker(I+K)=\dim\ker(I+K^*)<\infty$ for a compact operator $K$ on a Hilbert space; [Finite-rank perturbation preserves the Fredholm index](../../operator-theory/compact-and-fredholm/homotopy-invariance-of-the-fredholm-index/index-add-has-finite-range.md) is one route to it.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=151), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §4.3, Theorem 4.10, printed p. 139, for the polar decomposition, which defines $|X|$ and the partial isometry $W$ with its initial and final spaces; §6.3, Lemma 6.11, printed p. 165, for the Hilbert–Schmidt norm $\|\cdot\|_2$, computed in an orthonormal basis. The main result is derived here.
