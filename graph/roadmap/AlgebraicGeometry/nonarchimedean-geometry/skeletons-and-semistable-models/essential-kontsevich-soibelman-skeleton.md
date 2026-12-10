# Kontsevich–Soibelman essential skeleton and weight functions

For a smooth proper $K$-variety $X$ with nontrivial pluricanonical form $\omega \in H^0(X, \omega_X^{\otimes m})$, the Kontsevich–Soibelman essential skeleton $\operatorname{Sk}(X)$ is the minimal locus of the Mustață–Nicaise weight function $\operatorname{wt}_\omega$ on $X^{\mathrm{an}}$.

Let $K$ be a complete discretely valued field whose residue field $\tilde{K}$ is algebraically closed of characteristic $0$ (so $\operatorname{char}(K) = 0$ as well), and let $X$ be a smooth proper connected variety of dimension $d$ over $K$ with nonnegative Kodaira dimension (in particular, a Calabi–Yau variety with $\omega_X \cong \mathcal{O}_X$). Given a nonzero regular $m$-pluricanonical form $\omega \in H^0(X, \omega_X^{\otimes m}) \setminus \{0\}$ ($m \ge 1$), the **Mustață–Nicaise weight function** $\operatorname{wt}_\omega : X^{\mathrm{an}} \to \mathbb{R} \cup \{+\infty\}$ is defined on divisorial points $x_E$ associated to irreducible components $E$ of snc models $\mathcal{X}$ via logarithmic discrepancy and extended continuously to every snc skeleton $\operatorname{Sk}(\mathcal{X})$ and by lower semicontinuity via $\operatorname{wt}_\omega(x) = \sup_{\mathcal{X}} \operatorname{wt}_\omega(\tau_{\mathcal{X}}(x))$.

The **Kontsevich–Soibelman skeleton** of $(X, \omega)$ is the minimal locus

$$\operatorname{Sk}(X, \omega) = \left\{ x \in X^{\mathrm{an}} : \operatorname{wt}_\omega(x) = \inf_{y \in X^{\mathrm{an}}} \operatorname{wt}_\omega(y) \right\},$$

and the **essential skeleton** $\operatorname{Sk}(X)$ is the union of $\operatorname{Sk}(X, \omega)$ over all nonzero pluricanonical forms $\omega$. It is a finite union of closed faces of $\operatorname{Sk}(\mathcal{X})$ for every snc model $\mathcal{X}$, independent of the choice of model, and coincides with the dual complex of a good dlt minimal model when one exists.

## Depends on

- [Strictly semistable formal model and higher-dimensional dual complex](strictly-semistable-formal-model-and-dual-complex.md)
- [Berkovich skeleton and strong deformation retraction for strictly semistable models](berkovich-skeleton-and-retraction-in-higher-dimensions.md)

## Proof depends on

- [Berkovich skeleton and strong deformation retraction for strictly semistable models](berkovich-skeleton-and-retraction-in-higher-dimensions.md)
- [Berkovich analytification as the inverse limit of formal-model skeletons](inverse-limit-of-skeletons-of-formal-models.md)

## Expansion

Expand into: (1) definition of the log canonical bundle $\omega_{\mathcal{X}/R}^{\log}$ on an snc model $\mathcal{X}$ and the log discrepancy / weight $\operatorname{wt}_\omega(x_E)$ of a divisorial valuation; (2) proof of piecewise linearity and monotonicity of $\operatorname{wt}_\omega$ under Berkovich retraction $\operatorname{wt}_\omega(x) \ge \operatorname{wt}_\omega(\tau_{\mathcal{X}}(x))$ (Mustață–Nicaise, Theorem 4.5.5); (3) proof that $\operatorname{Sk}(X, \omega)$ is a closed subcomplex of $\operatorname{Sk}(\mathcal{X})$ independent of the snc model (Theorem 4.7.5); and (4) the Nicaise–Xu comparison identifying $\operatorname{Sk}(X)$ with the dual complex of a good dlt minimal model and proving homotopy equivalence in the maximal degeneration / Calabi–Yau case.

## Sources

- Mircea Mustață and Johannes Nicaise, *Weight functions on non-Archimedean analytic spaces and the Kontsevich–Soibelman skeleton*, Algebraic Geometry 2 (2015), no. 3, 365–404 ([doi:10.14231/AG-2015-016](https://doi.org/10.14231/AG-2015-016)), Sections 3–4, Definition 4.3.1, Theorem 4.5.5, and Theorem 4.7.5, pp. 383–396.
- Johannes Nicaise and Chenyang Xu, *The essential skeleton of a degeneration of algebraic varieties*, American Journal of Mathematics 138 (2016), no. 6, 1645–1667 ([doi:10.1353/ajm.2016.0049](https://doi.org/10.1353/ajm.2016.0049)), Theorem 3.3.3 and Section 4, pp. 1656–1665.
