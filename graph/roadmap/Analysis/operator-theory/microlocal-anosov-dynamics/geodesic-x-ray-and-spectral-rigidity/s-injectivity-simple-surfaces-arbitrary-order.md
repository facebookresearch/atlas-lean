# Tensor tomography of arbitrary order on simple surfaces

On every simple smooth Riemannian surface $(M, g)$ of dimension $2$, the geodesic X-ray transform $I_m$ is solenoidally injective for symmetric covariant tensor fields of every order $m \ge 0$, resolving the two-dimensional tensor tomography problem without curvature sign restrictions.

Let $(M, g)$ be a simple smooth Riemannian surface ($\dim M = 2$) with smooth boundary $\partial M$, and let $m \ge 0$ be any integer.

**Theorem (Paternain–Salo–Uhlmann).** The geodesic X-ray transform $I_m$ on $(M, g)$ is $s$-injective for every $m \ge 0$: if $f \in C^\infty(M; S^m T^*M)$ satisfies $I_m f = 0$ on $\partial_+ SM$, then $f = 0$ when $m = 0$, and there exists a unique $p \in C^\infty(M; S^{m-1} T^*M)$ with $p|_{\partial M} = 0$ such that $f = D p$ when $m \ge 1$.

## Expansion

A complete expansion of the Paternain–Salo–Uhlmann (2013) proof on simple surfaces should establish:

- **Pestov energy identity with no-conjugate-points positivity and Beurling transform:** combine the Pestov energy identity for $u|_{\partial SM} = 0$ solving $X u = -\pi_m^* f$ with the index-form positivity $\|X Z\|_{L^2}^2 - (R Z, Z)_{L^2} \ge 0$ (from absence of conjugate points on a simple surface) to prove that the higher-degree Fourier tail of $u$ satisfies the fiberwise holomorphic equation $\eta_- u_k = 0$ (reducing $s$-injectivity to vanishing of fiberwise holomorphic solutions of $X u = -\pi_m^* f$ modulo degree $< m$).
- **Existence of smooth fiberwise holomorphic integrating factors:** construct nonvanishing fiberwise holomorphic solutions of $X w = 0$ with prescribed boundary data using the surjectivity of $I_0^*$ (ellipticity of the normal operator $I_0^* I_0$) on simple surfaces, and multiply $u$ by such integrating factors to force $u_k = 0$ for all $|k| \ge m$.

- Define, for $u\in C^\infty(SM)$, its vertical Fourier modes: $V$ is the vertical vector field, the infinitesimal generator of the circle action on the fibers of $SM$; $H_k$ is the eigenspace of $-iV$ in $L^2(SM)$ for the eigenvalue $k\in\mathbb Z$; and $u_k\in H_k$ are the components of $u=\sum_{k\in\mathbb Z}u_k$. Call $u$ fiberwise holomorphic if $u_k=0$ for all $k<0$, even if $u_k=0$ for every odd $k$, and odd if $u_k=0$ for every even $k$ (Paternain, Salo and Uhlmann, 2013, author-accepted version, Section 2, pp. 4–5, Definition 2.1; published as Invent. Math. 193 (2013)).
- Prove that on a compact nontrapping surface $(M,g)$ with strictly convex boundary, if $f\in C^\infty(SM)$ has vanishing ray transform, then $u(x,v)=\int_0^{\tau(x,v)} f(\varphi_t(x,v))\,dt$ is smooth on $SM$ (used without proof in Paternain, Salo and Uhlmann, 2013, author-accepted version, Section 2, Proposition 2.5, pp. 6–7, citing G. P. Paternain, M. Salo and G. Uhlmann, 2011, *The attenuated ray transform for connections and Higgs fields*, arXiv:1108.1118, to appear in Geom. Funct. Anal., Proposition 5.2; published as Invent. Math. 193 (2013)).
- Prove that on a simple surface the adjoint $I_0^*:C^\infty_\alpha(\partial_+(SM))\to C^\infty(M)$ is surjective (used without proof in Paternain, Salo and Uhlmann, 2013, author-accepted version, Section 1, p. 3, citing L. Pestov and G. Uhlmann, *Two dimensional compact simple Riemannian manifolds are boundary distance rigid*, Ann. of Math. 161 (2005); published as Invent. Math. 193 (2013)).
- Prove that on a compact nontrapping surface with strictly convex boundary on which $I_0^*$ is surjective, for every smooth $1$-form $A_j\,dx^j$ there is a fiberwise holomorphic $w\in C^\infty(SM)$ with $Xw=-A_jv^j$ (Paternain, Salo and Uhlmann, 2013, author-accepted version, Section 2, Proposition 2.4 and its proof, p. 6; published as Invent. Math. 193 (2013)).
- Prove that for a purely imaginary $1$-form $A$ on $M$, with $\mu_\pm=\eta_\pm+A_\pm$ built from the Guillemin–Kazhdan operators $\eta_\pm=(X\pm iX_\perp)/2$, one has $[\mu_+,\mu_-]u=\tfrac{i}{2}\bigl(KVu+(\star F_A)u\bigr)$ (used without proof in Paternain, Salo and Uhlmann, 2013, author-accepted version, Section 4, formula (3), p. 11, citing G. P. Paternain, 2009, *Transparent connections over negatively curved surfaces*, J. Mod. Dyn. 3 (2009), Lemma 4.3; published as Invent. Math. 193 (2013)).
- Prove that on a compact oriented surface with smooth boundary, for a purely imaginary $1$-form $A$ and every $u\in C^\infty(SM)$ with $u|_{\partial(SM)}=0$, $\|(X+A)Vu\|^2-(KVu,Vu)+\|(X+A)u\|^2-\|V(X+A)u\|^2+(\star F_A Vu,u)=0$ (stated without proof in Paternain, Salo and Uhlmann, 2013, author-accepted version, Section 3, Proposition 3.3, p. 10; published as Invent. Math. 193 (2013)).
- Prove that on a simple surface, for a purely imaginary $1$-form $A$ on $M$, $\|(X+A)Vv\|^2-(KVv,Vv)\ge0$ for every $v\in C^\infty(SM)$ with $v|_{\partial(SM)}=0$ (used without proof in Paternain, Salo and Uhlmann, 2013, author-accepted version, Section 4, formula (4), p. 12, citing G. P. Paternain, M. Salo and G. Uhlmann, 2011, *The attenuated ray transform for connections and Higgs fields*, arXiv:1108.1118, to appear in Geom. Funct. Anal., Lemma 6.5; published as Invent. Math. 193 (2013)).
- Prove that on a simple surface, if $u\in C^\infty(SM)$ with $u|_{\partial(SM)}=0$ satisfies $Xu=-f$, where $m\ge0$ and $f_k=0$ for $k\le-m-1$, then $u_k=0$ for $k\le-m$ (Paternain, Salo and Uhlmann, 2013, author-accepted version, Section 4, Proposition 4.2 and its proof, pp. 10–12; published as Invent. Math. 193 (2013)).
- Prove that on a simple surface, if $u\in C^\infty(SM)$ with $u|_{\partial(SM)}=0$ satisfies $Xu=-f$, where $m\ge0$ and $f_k=0$ for $k\ge m+1$, then $u_k=0$ for $k\ge m$ (stated without proof in Paternain, Salo and Uhlmann, 2013, author-accepted version, Section 4, Proposition 4.3, pp. 10–11; published as Invent. Math. 193 (2013)).
- Prove that if $f$ is the restriction to $SM$ of a real symmetric $m$-tensor field and $u\in C^\infty(SM)$ with $u|_{\partial(SM)}=0$ satisfies $Xu=-f$, then $u$ is real-valued (used without proof in Paternain, Salo and Uhlmann, 2013, author-accepted version, Section 4, proof of Theorem 1.1, p. 10; published as Invent. Math. 193 (2013)).
- Prove that if $f$ is the restriction to $SM$ of a symmetric $m$-tensor field and $u\in C^\infty(SM)$ with $u|_{\partial(SM)}=0$ satisfies $Xu=-f$, then $u$ is odd when $m$ is even and even when $m$ is odd (used without proof in Paternain, Salo and Uhlmann, 2013, author-accepted version, Section 4, proof of Theorem 1.1, p. 10; published as Invent. Math. 193 (2013)).
- Prove that if $m\ge1$ and $h\in C^\infty(SM)$ is real-valued, has $h_k=0$ for $|k|\ge m$, is even when $m-1$ is even and odd when $m-1$ is odd, and $Xh$ is the restriction of a symmetric $m$-tensor field $f$, then $h$ is the restriction of a symmetric $(m-1)$-tensor field with $d^\sigma h=f$ (Paternain, Salo and Uhlmann, 2013, author-accepted version, Section 4, proof of Theorem 1.1, p. 10, with Section 2, p. 7; published as Invent. Math. 193 (2013)).

## Depends on

- [Solenoidal injectivity on simple manifolds for functions and one-forms](s-injectivity-simple-manifolds-functions-and-one-forms.md)
- [Pestov energy identity on unit tangent bundles](pestov-energy-identity.md)

## Proof depends on

- [Solenoidal injectivity on simple manifolds for functions and one-forms](s-injectivity-simple-manifolds-functions-and-one-forms.md)
- [Pestov energy identity on unit tangent bundles](pestov-energy-identity.md)

## Sources

- G. P. Paternain, M. Salo, and G. Uhlmann, *Tensor tomography on surfaces*, Invent. Math. 193 (2013), no. 1, 229–247, Theorem 1.1, [DOI: 10.1007/s00222-012-0432-1](https://doi.org/10.1007/s00222-012-0432-1).
- G. P. Paternain, M. Salo, and G. Uhlmann, *Geometric Inverse Problems: With Emphasis on Two Dimensions*, Cambridge University Press, 2023, Theorem 11.4.1, [DOI: 10.1017/9781009039901](https://doi.org/10.1017/9781009039901).
- G. P. Paternain, M. Salo, and G. Uhlmann, *Tensor tomography on surfaces*, author-accepted version (final draft), 2013, self-archived at https://jyx.jyu.fi/bitstreams/316dc528-cd34-4333-8245-f8c2e1f18215/download (SHA-256 16e8cd11f690d738e1a96db694b9341ec5e898ddc47af1cf81e63fc004f6eaa2), read; published as Invent. Math. 193 (2013), no. 1, 229–247. Step locators follow this version's page numbers.
