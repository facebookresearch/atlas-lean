# Ballwise Sobolev comparison for the one-phase energy

Let $n\ge 2$ and $u\in H^1_{\rm loc}(\mathbb R^n)$ be nonnegative almost everywhere. Write $u_B$ for its restriction to an open ball $B=B_r(a)$, where $a\in\mathbb R^n$ and $0<r<\infty$.

The **one-phase global minimizer** condition with nonnegative competitors is that for every such $B$,

$$
J_B(u_B)\le J_B(v)\qquad
\text{for every }v\in H^1(B)\text{ with }v\ge 0\text{ a.e. and }v-u_B\in H^1_0(B).
$$

Here $H^1(B)=W^{1,2}(B)$ and $H^1_0(B)$ is the closure of $C_c^\infty(B)$ in $H^1(B)$. The difference condition specifies the boundary data in the Sobolev sense, not by pointwise values of representatives on the sphere. The competitors need not be homogeneous or axially symmetric.

## Depends on

- [One-phase Bernoulli energy](one-phase-bernoulli-energy.md)
- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)

## Related topics

- [Trace characterization of W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/trace-characterization-of-zero-boundary-sobolev.md)

## Sources

- X. Fernández-Real, [*Overview and recent progress on the classical Bernoulli free boundary problem*](https://arxiv.org/pdf/2611.26636v1#page=4), §1, (2), p. 2, and §2, first display, p. 4, for the energy and the Sobolev comparison; §2.1, Theorem 5 and Figure 2, pp. 6–7, for the global example. The [arXiv:2611.26636v1 listing](https://arxiv.org/abs/2611.26636v1) identifies the accepted version at SeMA Journal (listing read 20 December 2026).
- D. De Silva, D. Jerison and H. Shahgholian, [*Inhomogeneous global minimizers to the one-phase free boundary problem*](https://arxiv.org/pdf/2106.14576v1#page=1), arXiv:2106.14576v1, §1.1, (1.1) and the paragraph defining global minimizers, p. 1, for the all-balls terminology. This supplementary reference does not specify the trace space.
