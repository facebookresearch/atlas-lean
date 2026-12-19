# Exterior quasieverywhere vanishing implies zero Sobolev boundary values

**Theorem (Kinnunen, Theorem 4.34).** Let $\Omega\subset\mathbb R^n$ be open, with $n\ge 1$ and $1<p<\infty$. Suppose that $u$ is a $p$-quasicontinuous representative of a function in $W^{1,p}(\mathbb R^n)$ and that $u=0$ $p$-quasieverywhere on $\mathbb R^n\setminus\Omega$. Then $u$ is a whole-space Sobolev norm limit of functions in $W^{1,p}(\mathbb R^n)$ with compact support in $\Omega$. In particular, $u|_\Omega\in W^{1,p}_0(\Omega)$, the closure of $C_c^\infty(\Omega)$ in $W^{1,p}(\Omega)$.

Here $\operatorname{cap}_p(E)$ is the inhomogeneous Sobolev capacity: the infimum of $\|f\|_{W^{1,p}(\mathbb R^n)}^p=\int_{\mathbb R^n}(|f|^p+|Df|^p)\,dx$ over $f\in W^{1,p}(\mathbb R^n)$ with $f\ge 1$ almost everywhere on an open neighborhood of $E$, with empty infimum $+\infty$. The notation $Df$ denotes the weak gradient. Quasieverywhere means outside a set of capacity zero, and quasicontinuity means that for each $\delta>0$ the restriction of $u$ to the complement of some open set of capacity less than $\delta$ is real-valued and continuous there.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)

## Proof sketch

By splitting into positive and negative parts, cutting off at large distances, and truncating at large heights, reduce to nonnegative, bounded $u$ with compact support. Given $\delta>0$, choose an open set $O$ of capacity less than $\delta$ outside which $u$ is continuous. The set $E=\{x\in\mathbb R^n\setminus\Omega:u(x)\ne0\}$ has capacity zero. By subadditivity and the admissible-function description of capacity, choose $0\le v_\delta\le1$ with $\|v_\delta\|_{W^{1,p}(\mathbb R^n)}^p<\delta$ and with representative equal to one on an open neighborhood of $O\cup E$.

For $0<\varepsilon<1$, set $u_\varepsilon=\max\{u-\varepsilon,0\}$. The cutoff lemma gives compact support in $\Omega$ for $(1-v_\delta)u_\varepsilon$. This product is Sobolev, and its restriction has zero Sobolev boundary values by the compact-support criterion. The truncations $u_\varepsilon$ converge to $u$ in the whole-space Sobolev norm. The product rule and the gradient formula for truncation give

$$
\|v_\delta u_\varepsilon\|_{W^{1,p}(\mathbb R^n)}
\le 2\|u\|_{L^\infty(\mathbb R^n)}\|v_\delta\|_{W^{1,p}(\mathbb R^n)}
+\|v_\delta Du\|_{L^p(\mathbb R^n)}.
$$

As $\delta\to0$, take a sequence along which $v_\delta\to0$ almost everywhere, using its convergence to zero in $L^p(\mathbb R^n)$. The last term tends to zero along this sequence by dominated convergence, since $|v_\delta Du|^p\le |Du|^p$. The products therefore approximate $u$ in the whole-space Sobolev norm as the cutoff errors and the truncation error tend to zero. Restriction to $\Omega$ and closedness of $W^{1,p}_0(\Omega)$ give the conclusion.

## Proof depends on

- [A cutoff gives a positive Sobolev truncation compact interior support](cutoff-gives-positive-truncation-compact-interior-support.md): the product vanishes on an open neighborhood of the exterior, so its support lies inside the domain.
- [Compact interior support gives zero Sobolev boundary values](../../function-spaces/sobolev-embedding-theorem/zero-extension-and-interior-approximation/compact-interior-support-gives-zero-boundary-values.md): each compactly supported Sobolev approximant restricts to a zero-boundary function.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.5, Theorem 4.34 and proof, pp. 115–117](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=118); [§4.1, Definition 4.1, Remark 4.2 and Theorem 4.4, pp. 92–95](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95); [§4.3, Definition 4.23 and Remark 4.24, p. 107](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110).
