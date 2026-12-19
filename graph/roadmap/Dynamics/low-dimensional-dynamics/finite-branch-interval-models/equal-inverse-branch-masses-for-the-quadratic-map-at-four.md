# Equal inverse-branch masses for the quadratic map at four

**Lemma (Paulin, correction to Exercise E.4, p. 30).** Let $Q:[0,1]\to[0,1]$ be given by $Q(x)=4x(1-x)$, and let $\mu$ have Lebesgue density $1/(\pi\sqrt{x(1-x)})$ on $(0,1)$ and no mass at $0$ or $1$. For any closed interval $J\subseteq[0,1]$, set $J_-=Q^{-1}(J)\cap[0,1/2]$ and $J_+=Q^{-1}(J)\cap[1/2,1]$. Then

$$
\mu(J_-)=\mu(J_+)=\tfrac12\mu(J).
$$

For a nondegenerate interval $J=[a,b]$, substitute $u=4x(1-x)$ on the increasing branch. In its interior, $du=4(1-2x)\,dx$, $1-2x=\sqrt{1-u}$, and $\sqrt{x(1-x)}=\sqrt{u}/2$. The resulting integral is

$$
\mu(J_-)=\frac{1}{2\pi}\int_a^b\frac{du}{\sqrt{u(1-u)}}=\tfrac12\mu(J),
$$

with improper integrals at $0$ or $1$. Reflection $x\mapsto1-x$ takes $J_-$ to $J_+$ and preserves the density, so the second branch has the same mass. When $J$ is a singleton, both branch preimages are singletons and all three masses are zero.

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), correction to Exercise E.4, p. 30 (inverse-branch integral and reflection symmetry).
