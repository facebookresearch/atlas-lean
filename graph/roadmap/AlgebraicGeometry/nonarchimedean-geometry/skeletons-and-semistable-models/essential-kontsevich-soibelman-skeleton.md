# Kontsevich–Soibelman essential skeleton and weight functions

For a smooth proper $K$-variety $X$ with nontrivial pluricanonical form $\omega \in H^0(X, \omega_X^{\otimes m})$, the Kontsevich–Soibelman essential skeleton $\operatorname{Sk}(X)$ is the minimal locus of the Mustață–Nicaise weight function $\operatorname{wt}_\omega$ on $X^{\mathrm{an}}$.

Let $K$ be a complete discretely valued field whose residue field $\tilde{K}$ is algebraically closed of characteristic $0$ (so $\operatorname{char}(K) = 0$ as well), and let $X$ be a smooth proper connected variety of dimension $d$ over $K$ with nonnegative Kodaira dimension (in particular, a Calabi–Yau variety with $\omega_X \cong \mathcal{O}_X$). Given a nonzero regular $m$-pluricanonical form $\omega \in H^0(X, \omega_X^{\otimes m}) \setminus \{0\}$ ($m \ge 1$), the **Mustață–Nicaise weight function** $\operatorname{wt}_\omega : X^{\mathrm{an}} \to \mathbb{R} \cup \{+\infty\}$ is defined on divisorial points $x_E$ associated to irreducible components $E$ of snc models $\mathcal{X}$ via logarithmic discrepancy and extended continuously to every snc skeleton $\operatorname{Sk}(\mathcal{X})$ and by lower semicontinuity via $\operatorname{wt}_\omega(x) = \sup_{\mathcal{X}} \operatorname{wt}_\omega(\tau_{\mathcal{X}}(x))$.

The **Kontsevich–Soibelman skeleton** of $(X, \omega)$ is the minimal locus

$$\operatorname{Sk}(X, \omega) = \left\{ x \in X^{\mathrm{an}} : \operatorname{wt}_\omega(x) = \inf_{y \in X^{\mathrm{an}}} \operatorname{wt}_\omega(y) \right\},$$

and the **essential skeleton** $\operatorname{Sk}(X)$ is the union of $\operatorname{Sk}(X, \omega)$ over all nonzero pluricanonical forms $\omega$. It is a finite union of closed faces of $\operatorname{Sk}(\mathcal{X})$ for every snc model $\mathcal{X}$, independent of the choice of model, and coincides with the dual complex of a good dlt minimal model when one exists.

## Depends on

- [Strictly semistable formal model and higher-dimensional dual complex](strictly-semistable-formal-model-and-dual-complex.md)
- [Berkovich skeleton and strong deformation retraction for strictly semistable models](berkovich-skeleton-and-retraction-in-higher-dimensions.md)
- [Sncd-model and its Berkovich skeleton](sncd-model-and-its-berkovich-skeleton.md)
- [Weight of a pluricanonical form at a divisorial point](weight-of-a-pluricanonical-form-at-a-divisorial-point.md)
- [Weight function of a pluricanonical form on the Berkovich analytification](weight-function-of-a-pluricanonical-form.md)
- [Dlt-model of a degeneration and its skeleton](dlt-model-of-a-degeneration-and-its-skeleton.md)

## Proof depends on

- [Berkovich skeleton and strong deformation retraction for strictly semistable models](berkovich-skeleton-and-retraction-in-higher-dimensions.md)
- [Berkovich analytification as the inverse limit of formal-model skeletons](inverse-limit-of-skeletons-of-formal-models.md)
- [The divisorial weight does not depend on the model](divisorial-weight-does-not-depend-on-the-model.md)
- [The weight function on a proper sncd skeleton is affine on faces](weight-function-on-a-proper-sncd-skeleton-is-affine-on-faces.md)
- [The weight function increases under retraction to an sncd skeleton](weight-function-increases-under-retraction-to-an-sncd-skeleton.md)
- [Minimal locus of the weight function on a proper sncd-model](minimal-locus-of-the-weight-function-on-a-proper-sncd-model.md)
- [The essential skeleton equals the skeleton of a good minimal dlt-model](essential-skeleton-equals-the-skeleton-of-a-good-minimal-dlt-model.md)
- [The essential skeleton is a strong deformation retract](essential-skeleton-is-a-strong-deformation-retract.md)

## Expansion

- Define, for an sncd-model $\mathcal Y$ of $X$, the log canonical bundle $\omega^{\log}_{\mathcal Y/R}=\omega_{\mathcal Y^+/S^+}$, the relative canonical sheaf of $\mathcal Y$ with the divisorial log structure of $\mathcal Y_k$ over $\operatorname{Spec}R$ with the log structure of its closed point (Nicaise and Xu, 2016, arXiv:1307.4041v2, (3.2.2), p. 8).
- Prove that $\omega^{\log}_{\mathcal Y/R}=\omega_{\mathcal Y/R}\bigl((\mathcal Y_k)_{\mathrm{red}}-\mathcal Y_k\bigr)$ as subsheaves of $j_*\omega_{\mathcal Y_K/K}$, where $j\colon\mathcal Y_K\to\mathcal Y$ is the inclusion (stated without proof in Nicaise and Xu, 2016, arXiv:1307.4041v2, (3.2.2), p. 8).
- Prove that for every sncd-model $\mathcal X$ of $X$ and every $x\in\operatorname{Sk}(\mathcal X)$, $\operatorname{wt}_\omega(x)=v_x\bigl(\operatorname{div}^{\log}_{\mathcal X}(\omega)\bigr)+m$, where $\operatorname{div}^{\log}_{\mathcal X}(\omega)$ is the divisor of $\omega$ as a rational section of $(\omega^{\log}_{\mathcal X/R})^{\otimes m}$ (Nicaise and Xu, 2016, arXiv:1307.4041v2, (3.2.2), p. 8).
- Prove that, when $X$ has nonnegative Kodaira dimension and $\mathcal X$ is a proper sncd-model of $X$, $\operatorname{Sk}(X)$ is a nonempty union of closed faces of $\operatorname{Sk}(\mathcal X)$ (Mustață and Nicaise, 2015, §4.10.2, p. 392).
- Prove that for every sncd-model $\mathcal Y$ of $X$ the map $\operatorname{Sk}_{\mathcal Y}\colon|\Delta(\mathcal Y_k)|\to\operatorname{Sk}(\mathcal Y)$ is a homeomorphism (Mustață and Nicaise, 2015, Proposition 3.1.4 and its proof, pp. 376–377).
- Prove that for a dlt-model $\mathcal X$, the dual complex of the pair $(\mathcal X,(\mathcal X_s)_{\mathrm{red}})$ equals the dual intersection complex of the strict normal crossings divisor $\mathcal X^{\mathrm{snc}}_s$ (stated without proof in Nicaise and Xu, 2016, arXiv:1307.4041v2, (2.3.4), p. 5, citing Kollár, 2013, 4.16).
- Prove that $\operatorname{Sk}(X)$ equals the skeleton of a good minimal dlt-model of $X$ when $X$ is not the base change of a variety over a smooth algebraic curve (not covered in Nicaise and Xu, 2016, arXiv:1307.4041v2, Theorem 3.3.3, p. 11).

## Sources

- Mircea Mustață and Johannes Nicaise, *Weight functions on non-Archimedean analytic spaces and the Kontsevich–Soibelman skeleton*, Algebraic Geometry 2 (2015), no. 3, 365–404 ([doi:10.14231/AG-2015-016](https://doi.org/10.14231/AG-2015-016)), Sections 3–4, Definition 4.3.1, Theorem 4.5.5, and Theorem 4.7.5, pp. 383–396.
- Johannes Nicaise and Chenyang Xu, *The essential skeleton of a degeneration of algebraic varieties*, American Journal of Mathematics 138 (2016), no. 6, 1645–1667 ([doi:10.1353/ajm.2016.0049](https://doi.org/10.1353/ajm.2016.0049)), Theorem 3.3.3 and Section 4, pp. 1656–1665.
- Johannes Nicaise and Chenyang Xu, *The essential skeleton of a degeneration of algebraic varieties*, [arXiv:1307.4041v2](https://arxiv.org/abs/1307.4041v2) (2016), published as American Journal of Mathematics 138 (2016), no. 6, 1645–1667, (2.2.1)–(2.3.4), pp. 4–5, (3.1.2), p. 7, (3.2.2), p. 8, Theorem 3.3.3, p. 11, and Corollary 3.3.5, p. 12.
