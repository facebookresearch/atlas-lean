# Volume bound for zero-boundary Sobolev functions

Let $n\ge2$ and let $\Omega\subseteq\mathbb R^n$ be a nonempty open set of finite Lebesgue measure. Suppose $1\le p<\infty$ and $u\in W^{1,p}_0(\Omega)$ is real. Take the exponent $q$ in the following range:

- If $p<n$, take $1\le q\le np/(n-p)$.
- If $p\ge n$, take any $1\le q<\infty$.

There is a constant $C(n,p,q)$ independent of $u$ and $\Omega$ such that

$$
 \|u\|_{L^q(\Omega)}\le C(n,p,q)\,|\Omega|^{1/n-1/p+1/q}\,\|Du\|_{L^p(\Omega)}.
$$

Here $Du$ is the weak gradient, and the zero boundary condition is closure of $C_c^\infty(\Omega)$ in the Sobolev norm. The set need not be bounded or have a smooth boundary.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Weak derivative](is-weak-deriv.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Gagliardo–Nirenberg–Sobolev inequality on Euclidean space](../sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-sobolev-inequality-rn.md): apply the subcritical whole-space estimate to the zero extension; its gradient vanishes almost everywhere outside the open set.
- [Comparison of $L^p$ seminorms for $p \le q$](../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md): compare exponents on the finite-measure set. When $p\ge n$ and $q>p$, use the auxiliary exponent $r=nq/(n+q)$ with $r^*=q$; for $q\le p$ first use an exponent larger than $p$ and then lower it.
- [Closedness of the whole-space weak gradient in $L^p$](closedness-of-the-whole-space-weak-gradient.md): applied to the zero extensions of the compactly supported smooth approximants, this identifies the weak gradient of the limit as the zero extension of $Du$.

## Expansion


Write $E$ for extension by zero and take $u_j\in C_c^\infty(\Omega)$ converging to $u$ in $W^{1,p}(\Omega)$. Each $Eu_j$ is smooth and compactly supported on $\mathbb R^n$: $u_j$ vanishes near the boundary, so the classical gradient extends by zero there and is also the weak gradient (Kinnunen, §1.1, Notation, p. 1, and Remark 1.3(1), p. 3). Extension by zero preserves the $L^p$ norms, since the integrands vanish off $\Omega$. Thus $Eu_j\to Eu$ and $D(Eu_j)\to E(Du)$ in their respective whole-space $L^p$ spaces. Closedness gives $Eu\in W^{1,p}(\mathbb R^n)$ and $D(Eu)=E(Du)$ almost everywhere (Kinnunen, §1.4, Theorem 1.15, proof Step 3, pp. 12–13). The remaining step is to write out the finite-measure exponent reduction outlined above, including the passage through an exponent greater than $p$ when $p\ge n$ and $q\le p$.

## Related topics

- [Poincaré inequality on W^{1,p}_0(U)](../sobolev-spaces-and-variational-foundations/poincare-inequality-for-w1p0.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§3.1, Corollary 3.7 and proof, p. 67](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=70); [Theorem 3.3, p. 62](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=65) (whole-space inequality) and [§1.9, Theorem 1.25, p. 22](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=25) (zero extension).
