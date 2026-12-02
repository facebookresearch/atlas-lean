# Penrose transform for massless free fields

**Theorem (Penrose).** For each half-integer $h$, holomorphic massless free fields of helicity $h$ on complexified Minkowski space correspond bijectively to the sheaf cohomology group $H^1(\mathbb{PT} \setminus I, \mathcal{O}(-2h-2))$, by contour integrals over the twistor lines.

Notation is that of [twistor space and the incidence relation](twistor-space-and-incidence.md). The lines $L_x$ of the [Klein correspondence](klein-correspondence.md) are the lines of $\mathbb{PT}$ not meeting $I$; $\mathcal{O}(k)$ is the sheaf of holomorphic functions of homogeneity degree $k$ in $Z$. On an open set $U \subset \mathbb{CM}$, a massless free field of helicity $h$ is:

- for $h > 0$, a holomorphic symmetric spinor field $\varphi_{A'B' \dots C'}$ with $2h$ indices and $\nabla^{AA'} \varphi_{A'B' \dots C'} = 0$;
- for $h < 0$, a holomorphic symmetric spinor field $\varphi_{AB \dots C}$ with $2|h|$ indices and $\nabla^{AA'} \varphi_{AB \dots C} = 0$;
- for $h = 0$, a holomorphic function $\varphi$ with $\square \varphi = 0$.

Precise form. For each half-integer $h$ there is an isomorphism from $H^1(\mathbb{PT} \setminus I, \mathcal{O}(-2h-2))$ onto the helicity-$h$ fields on $U = \mathbb{CM}$ (for $h < 0$ the representatives have degree $2|h| - 2$). For $h > 0$ and a Čech representative $f$ on a two-set cover, it is given by the contour integral

$$
\varphi_{A' \dots C'}(x) = \frac{1}{2 \pi i} \oint \pi_{A'} \cdots \pi_{C'}\, f(i x \pi, \pi)\, \pi_{E'}\, d\pi^{E'},
$$

taken over a contour in $L_x$ separating the singularities of $f$; for $h \le 0$ the integrand is $f$ itself ($h = 0$) or its $2|h|$-fold derivative in $\omega$ ($h < 0$).

## Depends on

- [Twistor space and the incidence relation](twistor-space-and-incidence.md)
- [Klein correspondence for complexified Minkowski space](klein-correspondence.md)

## Proof depends on

- [Klein correspondence for complexified Minkowski space](klein-correspondence.md)

## Expansion

This node is to be broken down. A good expansion adds pages for: Čech cohomology of a complex manifold with values in a holomorphic line bundle, and Leray covers; the line bundles $\mathcal{O}(k)$ on $\mathbb{CP}^3$ and their cohomology on the lines $L_x \cong \mathbb{CP}^1$, where $H^1(\mathbb{CP}^1, \mathcal{O}(k))$ vanishes for $k \ge -1$; the correspondence space $\mathbb{F} = \{(x, [Z]) : Z \text{ incident with } x\}$ with its two projections; the pull-back and push-forward (the relative de Rham resolution) along that double fibration; the massless field equations as above; and the contour-integral formula as the explicit form of the isomorphism.

A separate page can treat the forward-tube analogue. Let the forward tube $\mathbb{CM}^{+}$ be the set of $x \in \mathbb{CM}$ whose line lies in $\mathbb{PT}^{+}$ ([real points and light rays](null-twistors-and-light-rays.md) describes it). The question is which cohomology group and which boundary-value conditions realize the forward-tube correspondence. Atiyah, Dunajski and Mason (Section 2.3) describe wave-equation solutions extending to a future tube, but write their cohomology group on $\mathbb{PT}=\mathbb{CP}^3-\mathbb{CP}^1$, not on $\mathbb{PT}^{+}$. Neither a transform on $\mathbb{PT}^{+}$ nor a positive-frequency boundary-value theorem is asserted here.

## Sources

- M. G. Eastwood, R. Penrose and R. O. Wells, Jr., "Cohomology and massless fields", Communications in Mathematical Physics 78 (1981), 305–351. https://doi.org/10.1007/BF01942327
- R. S. Ward and R. O. Wells, Jr., *Twistor Geometry and Field Theory*, Cambridge University Press, 1990. https://doi.org/10.1017/CBO9780511524493
- S. A. Huggett and K. P. Tod, *An Introduction to Twistor Theory*, 2nd edition, Cambridge University Press, 1994. https://doi.org/10.1017/CBO9780511624018
- M. Wolf, "A first course on twistors, integrability and gluon scattering amplitudes", Journal of Physics A 43 (2010), 393001; arXiv:1001.3871v2, Section 2, eqs. (2.1)–(2.6) and Theorem 2.2 (the statement). Wolf uses the incidence $z^\alpha = x^{\alpha\dot\beta}\lambda_{\dot\beta}$, eq. (1.16); this page translates his formulas to the incidence $\omega = i x \pi$ by $\omega=i z$, $\pi=\lambda$. In these coordinates a representative becomes $f(\omega,\pi)=f_{\mathrm{Wolf}}(-i\omega,\pi)$. https://doi.org/10.1088/1751-8113/43/39/393001
- M. Atiyah, M. Dunajski and L. J. Mason, "Twistor theory at fifty: from contour integrals to twistor strings", Proceedings of the Royal Society A 473 (2017), 20170530; arXiv:1704.07464v2, Section 2.3 (the contour integral as a cohomology class on $L_x$, and the forward-tube remark in the Expansion). https://doi.org/10.1098/rspa.2017.0530
