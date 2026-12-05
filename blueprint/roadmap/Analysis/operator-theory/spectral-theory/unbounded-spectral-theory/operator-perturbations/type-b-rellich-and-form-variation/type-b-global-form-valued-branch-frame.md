# A persistent type(B) eigenbranch has a global form-holomorphic orthonormal frame

Let $P_\lambda$ be the persistent projection of a global scalar eigenvalue branch $\lambda$ on the real interval $I$, of rank $m$. Fix $t_0\in I$ and give the common form domain the complete form norm of $q_{t_0}$, denoting the resulting space by $Q_0$. For any $H$-orthonormal basis $e_1,\ldots,e_m$ of $P_\lambda(t_0)H$, there is a complex neighborhood $V_\lambda\subset U$ of $I$ and a family $\phi_j:V_\lambda\to Q_0$ holomorphic in the form norm, with $\phi_j(t_0)=e_j$. For every real $x\in I$ the vectors form an $H$-orthonormal basis of $P_\lambda(x)H$. For every $z\in V_\lambda$ each $\phi_j(z)$ lies in $D(A(z))$ and satisfies $A(z)\phi_j(z)=\lambda(z)\phi_j(z)$, with $\lambda$ denoting its holomorphic extension there.

## Proof sketch

Apply global analytic projection transport to the initial basis in $H$. For each real $x$, let $P_x(z)$ be the Riesz projection of the finite cluster around $\lambda(x)$ on a small complex disc. The persistent projection has range in $P_x(z)H$ there. Lift $P_x(z)$ to a norm-holomorphic map $H\to Q_0$ using the form-valued resolvent and equivalence of the fixed-reference form norms. Apply the lift to the transported vectors. Their images in $H$ are the transported vectors, since $P_x$ is the identity on the branch range. Injectivity of the form inclusion makes the local lifts agree on overlaps. The complex eigen-equation follows from the range property of the persistent projection, not from differentiating moving operator domains.

## Depends on

- [A global type(B) eigenvalue branch has a persistent finite-rank projection](type-b-persistent-eigenbranch-projection.md)
- [Closedness is completeness of the form space](../sectorial-form-foundations/closed-sectorial-form-hilbert-space.md)

## Proof depends on

- [A finite-rank analytic orthogonal projection has a global analytic orthonormal frame on an interval](../analytic-projection-evolution/analytic-orthonormal-frame-for-a-projection.md)
- [A type(B) resolvent is holomorphic into the fixed form domain](../form-holomorphic-families/type-b-resolvent-form-range-holomorphy.md)
- [Form norms on a common closed domain are equivalent](../form-holomorphic-families/common-form-norm-equivalence.md)
- [The Riesz spectral projection on a resolvent circle](../riesz-projections-and-eigenvalue-variation/riesz-spectral-projection.md)
- [The Riesz projection separates the operator spectra](../riesz-projections-and-eigenvalue-variation/riesz-spectral-decomposition.md)

## Sources

- Tosio Kato, [Perturbation Theory for Linear Operators](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), corrected second edition, Springer, 1995 reprint, VII §3.2, p.387 and footnote 1, for the unitary transport of the orthonormal frame, and II §6.2, p.122. VII §4.2, (4.6) and the form-norm observation before (4.9), with (4.10), pp.396–397, give the form-range upgrade; VII Remark 4.22, p.408, supplies the global type(B) setting.
