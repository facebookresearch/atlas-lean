# Penrose transform for massless free fields

**Theorem (Penrose; Eastwood, Penrose and Wells).** For each half-integer $h$, holomorphic massless free fields of helicity $h$ on complexified Minkowski space correspond bijectively to the sheaf cohomology group $H^1(\mathbb{PT} \setminus I, \mathcal{O}(-2h-2))$, by contour integrals over the twistor lines; for $h = 0$ the same holds on the forward tube with $\mathbb{PT}^{+}$.

Notation is that of [twistor space and the incidence relation](twistor-space-and-incidence.md). The lines $L_x$ of the [Klein correspondence](klein-correspondence.md) are the lines of $\mathbb{PT}$ not meeting $I$; the forward tube $\mathbb{CM}^{+}$ is the set of $x \in \mathbb{CM}$ whose line lies in $\mathbb{PT}^{+}$; $\mathcal{O}(k)$ is the sheaf of holomorphic functions of homogeneity degree $k$ in $Z$. On an open set $U \subset \mathbb{CM}$, a massless free field of helicity $h$ is:

- for $h > 0$, a holomorphic symmetric spinor field $\varphi_{A'B' \dots C'}$ with $2h$ indices and $\nabla^{AA'} \varphi_{A'B' \dots C'} = 0$;
- for $h < 0$, a holomorphic symmetric spinor field $\varphi_{AB \dots C}$ with $2|h|$ indices and $\nabla^{AA'} \varphi_{AB \dots C} = 0$;
- for $h = 0$, a holomorphic function $\varphi$ with $\square \varphi = 0$.

The two correspondences have different domains:

1. For each half-integer $h$ there is an isomorphism from $H^1(\mathbb{PT} \setminus I, \mathcal{O}(-2h-2))$ onto the helicity-$h$ fields on $U = \mathbb{CM}$ (for $h < 0$ the representatives have degree $2|h| - 2$). For $h > 0$ and a Čech representative $f$ on a two-set cover, it is given by the contour integral

    $$
    \varphi_{A' \dots C'}(x) = \frac{1}{2 \pi i} \oint \pi_{A'} \cdots \pi_{C'}\, f(i x \pi, \pi)\, \pi_{E'}\, d\pi^{E'},
    $$

    taken over a contour in $L_x$ separating the singularities of $f$; for $h \le 0$ the integrand is $f$ itself ($h = 0$) or its $2|h|$-fold derivative in $\omega$ ($h < 0$).

2. For $h = 0$, holomorphic solutions of $\square \varphi = 0$ on $U = \mathbb{CM}^{+}$ correspond one-to-one to $H^1(\mathbb{PT}^{+}, \mathcal{O}(-2))$, by the same contour integral.

## Depends on

- [Twistor space and the incidence relation](twistor-space-and-incidence.md)
- [Klein correspondence for complexified Minkowski space](klein-correspondence.md)

## Proof depends on

- [Klein correspondence for complexified Minkowski space](klein-correspondence.md)
- [Real points and light rays from null twistors](null-twistors-and-light-rays.md)

## Expansion

This node is to be broken down. A good expansion adds pages for: Čech cohomology of a complex manifold with values in a holomorphic line bundle, and Leray covers; the line bundles $\mathcal{O}(k)$ on $\mathbb{CP}^3$ and their cohomology on the lines $L_x \cong \mathbb{CP}^1$, where $H^1(\mathbb{CP}^1, \mathcal{O}(k))$ vanishes for $k \ge -1$; the correspondence space $\mathbb{F} = \{(x, [Z]) : Z \text{ incident with } x\}$ with its two projections; the pull-back and push-forward (the relative de Rham resolution) along that double fibration; the massless field equations as above; and the contour-integral formula as the explicit form of the isomorphism. The forward-tube form for every $h$, an isomorphism $H^1(\mathbb{PT}^{+}, \mathcal{O}(-2h-2)) \to$ helicity-$h$ fields on $\mathbb{CM}^{+}$ that is equivariant under $SU(2,2)$ (which preserves $\Sigma$ and hence $\mathbb{PT}^{+}$), is the theorem of Eastwood, Penrose and Wells; Wolf's and Atiyah–Dunajski–Mason's accounts state parts 1 and 2. Positive frequency of the boundary values on real Minkowski space corresponds to holomorphy on $\mathbb{CM}^{+}$, which is the twistor form of frequency splitting.

## Sources

- M. G. Eastwood, R. Penrose and R. O. Wells, Jr., "Cohomology and massless fields", Communications in Mathematical Physics 78 (1981), 305–351. https://doi.org/10.1007/BF01942327
- R. S. Ward and R. O. Wells, Jr., *Twistor Geometry and Field Theory*, Cambridge University Press, 1990. https://doi.org/10.1017/CBO9780511524493
- S. A. Huggett and K. P. Tod, *An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994. https://doi.org/10.1017/CBO9780511624018
- M. Wolf, "A first course on twistors, integrability and gluon scattering amplitudes", Journal of Physics A 43 (2010), 393001; arXiv:1001.3871v2, Section 2, eqs. (2.1)–(2.6) and Theorem 2.2 (part 1, with $\omega = i x \pi$). https://doi.org/10.1088/1751-8113/43/39/393001
- M. Atiyah, M. Dunajski and L. J. Mason, "Twistor theory at fifty: from contour integrals to twistor strings", Proceedings of the Royal Society A 473 (2017), 20170530; arXiv:1704.07464v2, Section 2.3 (part 2). https://doi.org/10.1098/rspa.2017.0530
