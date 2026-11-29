# Penrose transform for massless free fields

**Theorem (Eastwood, Penrose and Wells).** For each half-integer $h$, holomorphic massless free fields of helicity $h$ on the forward tube correspond bijectively and naturally to the sheaf cohomology group $H^1(\mathbb{PT}^{+}, \mathcal{O}(-2h-2))$.

Notation is that of [twistor space and the incidence relation](twistor-space-and-incidence.md). The forward tube $\mathbb{CM}^{+}$ is the set of $x \in \mathbb{CM}$ whose line $L_x$ ([Klein correspondence](klein-correspondence.md)) lies in $\mathbb{PT}^{+}$; $\mathcal{O}(k)$ is the sheaf of holomorphic functions of homogeneity degree $k$ in $Z$. A massless free field of helicity $h$ on $\mathbb{CM}^{+}$ is:

- for $h > 0$, a holomorphic symmetric spinor field $\varphi_{A'B' \dots C'}$ with $2h$ indices and $\nabla^{AA'} \varphi_{A'B' \dots C'} = 0$;
- for $h < 0$, a holomorphic symmetric spinor field $\varphi_{AB \dots C}$ with $2|h|$ indices and $\nabla^{AA'} \varphi_{AB \dots C} = 0$;
- for $h = 0$, a holomorphic function $\varphi$ with $\square \varphi = 0$.

There is an isomorphism, equivariant under $SU(2,2)$ (which preserves $\Sigma$ and hence $\mathbb{PT}^{+}$), from $H^1(\mathbb{PT}^{+}, \mathcal{O}(-2h-2))$ onto the space of these fields. For $h > 0$ and a Čech representative $f$ on a two-set cover, it is given by the contour integral

$$
\varphi_{A' \dots C'}(x) = \frac{1}{2 \pi i} \oint \pi_{A'} \cdots \pi_{C'}\, f(i x \pi, \pi)\, \pi_{E'}\, d\pi^{E'},
$$

taken over a contour in $L_x$ separating the singularities of $f$.

## Depends on

- [Twistor space and the incidence relation](twistor-space-and-incidence.md)
- [Klein correspondence for complexified Minkowski space](klein-correspondence.md)

## Proof depends on

- [Klein correspondence for complexified Minkowski space](klein-correspondence.md)
- [Real points and light rays from null twistors](null-twistors-and-light-rays.md)

## Expansion

This node is to be broken down. A good expansion adds pages for: Čech cohomology of a complex manifold with values in a holomorphic line bundle, and Leray covers; the line bundles $\mathcal{O}(k)$ on $\mathbb{CP}^3$ and their cohomology on the lines $L_x \cong \mathbb{CP}^1$, where $H^1(\mathbb{CP}^1, \mathcal{O}(k))$ vanishes for $k \ge -1$; the correspondence space $\mathbb{F} = \{(x, [Z]) : Z \text{ incident with } x\}$ with its two projections; the pull-back and push-forward (the relative de Rham resolution) along that double fibration; the massless field equations as above; and the contour-integral formula as the explicit form of the isomorphism. Positive frequency of the boundary values on real Minkowski space corresponds to holomorphy on $\mathbb{CM}^{+}$, which is the twistor form of frequency splitting.

## Sources

- M. G. Eastwood, R. Penrose and R. O. Wells, Jr., "Cohomology and massless fields", Communications in Mathematical Physics 78 (1981), 305–351. https://doi.org/10.1007/BF01942327
- R. S. Ward and R. O. Wells, Jr., *Twistor Geometry and Field Theory*, Cambridge University Press, 1990. https://doi.org/10.1017/CBO9780511524493
- S. A. Huggett and K. P. Tod, *An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994. https://doi.org/10.1017/CBO9780511624018
