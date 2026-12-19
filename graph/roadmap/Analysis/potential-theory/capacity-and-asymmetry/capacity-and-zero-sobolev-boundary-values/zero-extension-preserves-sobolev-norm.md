# Zero extension preserves the first-order Sobolev norm

**Theorem (Kinnunen, §1.9, Theorem 1.25, pp. 22–23).** Let $\Omega\subseteq\mathbb R^n$ be open and $1\le p<\infty$. Let $u\in W^{1,p}_0(\Omega)$, the closure in $W^{1,p}(\Omega)$ of the smooth functions compactly supported in $\Omega$. Define $U$ by taking $u$ on $\Omega$ and zero on $\mathbb R^n\setminus\Omega$. Then $U\in W^{1,p}(\mathbb R^n)$, and its weak gradient equals $\nabla u$ almost everywhere in $\Omega$ and zero almost everywhere in the complement. Consequently,

$$
\int_{\mathbb R^n} (|U|^p+|\nabla U|^p)\,dx
=\int_{\Omega} (|u|^p+|\nabla u|^p)\,dx.
$$

**Proof.** Take smooth functions $u_j$ compactly supported in $\Omega$ that converge to $u$ in $W^{1,p}(\Omega)$. For any smooth, compactly supported test function $\varphi$ on $\mathbb R^n$ and coordinate $i$, integration by parts gives $\int_\Omega u_j\,\partial_i\varphi\,dx=-\int_\Omega (\partial_i u_j)\varphi\,dx$. Hölder's inequality passes both integrals to the limit. Since $U=0$ off $\Omega$, the resulting identity on $\mathbb R^n$ identifies the weak derivative $\partial_i U$ with the zero extension of $\partial_i u$. The zero extensions of $u$ and its weak gradient belong to $L^p$, and integrating their energies gives the displayed equality.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§1.9, Theorem 1.25 and proof, pp. 22–23](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=25).
