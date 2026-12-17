# Kontsevich–Soibelman essential skeleton and weight functions

For a smooth proper $K$-variety $X$ with nontrivial pluricanonical form $\omega \in H^0(X, \omega_X^{\otimes m})$, the Kontsevich–Soibelman essential skeleton $\operatorname{Sk}(X)$ is the minimal locus of the Mustață–Nicaise weight function $\operatorname{wt}_\omega$ on $X^{\mathrm{an}}$.

Let $K$ be a complete discretely valued field whose residue field $\tilde{K}$ is algebraically closed of characteristic $0$ (so $\operatorname{char}(K) = 0$ as well), and let $X$ be a smooth proper connected variety of dimension $d$ over $K$ with nonnegative Kodaira dimension (in particular, a Calabi–Yau variety with $\omega_X \cong \mathcal{O}_X$). Given a nonzero regular $m$-pluricanonical form $\omega \in H^0(X, \omega_X^{\otimes m}) \setminus \{0\}$ ($m \ge 1$), the **Mustață–Nicaise weight function** $\operatorname{wt}_\omega : X^{\mathrm{an}} \to \mathbb{R} \cup \{+\infty\}$ is defined on divisorial points $x_E$ associated to irreducible components $E$ of snc models $\mathcal{X}$ via logarithmic discrepancy and extended continuously to every snc skeleton $\operatorname{Sk}(\mathcal{X})$ and by lower semicontinuity via $\operatorname{wt}_\omega(x) = \sup_{\mathcal{X}} \operatorname{wt}_\omega(\tau_{\mathcal{X}}(x))$.

The **Kontsevich–Soibelman skeleton** of $(X, \omega)$ is the minimal locus

$$\operatorname{Sk}(X, \omega) = \left\{ x \in X^{\mathrm{an}} : \operatorname{wt}_\omega(x) = \inf_{y \in X^{\mathrm{an}}} \operatorname{wt}_\omega(y) \right\},$$

and the **essential skeleton** $\operatorname{Sk}(X)$ is the union of $\operatorname{Sk}(X, \omega)$ over all nonzero pluricanonical forms $\omega$. It is a finite union of closed faces of $\operatorname{Sk}(\mathcal{X})$ for every snc model $\mathcal{X}$, independent of the choice of model, and coincides with the dual complex of a good dlt minimal model when one exists.

## Depends on

- [Strictly semistable formal model and higher-dimensional dual complex](strictly-semistable-formal-model-and-dual-complex.md)
- [Berkovich skeleton and strong deformation retraction for strictly semistable models](berkovich-skeleton-and-retraction-in-higher-dimensions.md)
- [Sncd-model and its Berkovich skeleton](../weight-functions-and-essential-skeletons/sncd-model-and-its-berkovich-skeleton.md)
- [Weight of a pluricanonical form at a divisorial point](../weight-functions-and-essential-skeletons/weight-of-a-pluricanonical-form-at-a-divisorial-point.md)
- [Weight function of a pluricanonical form on the Berkovich analytification](../weight-functions-and-essential-skeletons/weight-function-of-a-pluricanonical-form.md)
- [Dlt-model of a degeneration and its skeleton](../weight-functions-and-essential-skeletons/dlt-model-of-a-degeneration-and-its-skeleton.md)

## Proof depends on

- [Berkovich skeleton and strong deformation retraction for strictly semistable models](berkovich-skeleton-and-retraction-in-higher-dimensions.md)
- [Berkovich analytification as the inverse limit of formal-model skeletons](inverse-limit-of-skeletons-of-formal-models.md)
- [The divisorial weight does not depend on the model](../weight-functions-and-essential-skeletons/divisorial-weight-does-not-depend-on-the-model.md)
- [Piecewise affinity of the weight function on a proper sncd skeleton](../weight-functions-and-essential-skeletons/piecewise-affinity-of-the-weight-function-on-a-proper-sncd-skeleton.md)
- [The weight function increases under retraction to an sncd skeleton](../weight-functions-and-essential-skeletons/weight-function-increases-under-retraction-to-an-sncd-skeleton.md)
- [Minimal locus of the weight function on a proper sncd-model](../weight-functions-and-essential-skeletons/minimal-locus-of-the-weight-function-on-a-proper-sncd-model.md)
- [The essential skeleton equals the skeleton of a good minimal dlt-model](../weight-functions-and-essential-skeletons/essential-skeleton-equals-the-skeleton-of-a-good-minimal-dlt-model.md)
- [The essential skeleton is a strong deformation retract](../weight-functions-and-essential-skeletons/essential-skeleton-is-a-strong-deformation-retract.md)

## Expansion

Expand into: for $X$ not defined over a smooth algebraic curve, the identification of $\operatorname{Sk}(X)$ with the dual complex of a good dlt minimal model, and the homotopy equivalence $\operatorname{Sk}(X)\simeq X^{\mathrm{an}}$ in the Calabi–Yau case.

- Define, for an sncd-model $\mathcal Y$ of $X$, the log canonical bundle $\omega^{\log}_{\mathcal Y/R}=\omega_{\mathcal Y^+/S^+}$, the relative canonical sheaf of $\mathcal Y$ with the divisorial log structure of $\mathcal Y_k$ over $\operatorname{Spec}R$ with the log structure of its closed point (Nicaise and Xu, 2016, arXiv:1307.4041v2, (3.2.2), p. 8).
- Prove that $\omega^{\log}_{\mathcal Y/R}=\omega_{\mathcal Y/R}\bigl((\mathcal Y_k)_{\mathrm{red}}-\mathcal Y_k\bigr)$ as subsheaves of $j_*\omega_{\mathcal Y_K/K}$, where $j\colon\mathcal Y_K\to\mathcal Y$ is the inclusion (stated without proof in Nicaise and Xu, 2016, arXiv:1307.4041v2, (3.2.2), p. 8).
- Prove that for every sncd-model $\mathcal X$ of $X$ and every $x\in\operatorname{Sk}(\mathcal X)$, $\operatorname{wt}_\omega(x)=v_x\bigl(\operatorname{div}^{\log}_{\mathcal X}(\omega)\bigr)+m$, where $\operatorname{div}^{\log}_{\mathcal X}(\omega)$ is the divisor of $\omega$ as a rational section of $(\omega^{\log}_{\mathcal X/R})^{\otimes m}$ (stated without proof in Nicaise and Xu, 2016, arXiv:1307.4041v2, (3.2.2), p. 8, which writes it only for snc-models over a smooth algebraic curve; the step goes beyond it).
- Prove that for every nonzero regular pluricanonical form $\omega$ on $X$ and every proper sncd-model $\mathcal X$ of $X$, $\operatorname{Sk}(X,\omega)$ is a nonempty compact union of open faces of $\operatorname{Sk}(\mathcal X)$ ([Minimal locus of the weight function on a proper sncd-model](../weight-functions-and-essential-skeletons/minimal-locus-of-the-weight-function-on-a-proper-sncd-model.md); stated without proof in Mustață and Nicaise, 2015, Theorem 4.7.5 and its proof, pp. 391–392).
- Prove that a compact subset of $\operatorname{Sk}(\mathcal X)$ that is a union of open faces is a union of closed faces (used without proof in Mustață and Nicaise, 2015, §4.10.2, p. 392).
- Prove that for every sncd-model $\mathcal Y$ of $X$, every distinct components $E_1,\dots,E_r$ of $\mathcal Y_k$ through a generic point $\xi$ of their intersection, and every nonzero $f\in\mathcal O_{\mathcal Y,\xi}$, the map $\alpha\mapsto v_\alpha(f)$ on $\{\alpha\in\mathbb R_{\ge0}^r:\sum_i\alpha_iN_i=1\}$ is continuous (stated without proof in Mustață and Nicaise, 2015, proof of Proposition 3.1.4, p. 377).
- Prove that for every sncd-model $\mathcal Y$ of $X$ the map $\operatorname{Sk}_{\mathcal Y}\colon|\Delta(\mathcal Y_k)|\to\operatorname{Sk}(\mathcal Y)$ is a homeomorphism (Mustață and Nicaise, 2015, Proposition 3.1.4 and its proof, pp. 376–377).
- Prove that for a dlt-model $\mathcal X$, the log canonical centers of $(\mathcal X,(\mathcal X_s)_{\mathrm{red}})$ are the irreducible components of intersections of irreducible components of $(\mathcal X_s)_{\mathrm{red}}$ (used without proof in Nicaise and Xu, 2016, arXiv:1307.4041v2, (2.3.4), p. 5, citing Kollár, 2013, *Singularities of the minimal model program*, 4.16).
- Prove that these log canonical centers are the closures in $\mathcal X_s$ of the connected components of intersections of irreducible components of $\mathcal X^{\mathrm{snc}}_s$ (stated without proof in Nicaise and Xu, 2016, arXiv:1307.4041v2, (2.3.4), p. 5).
- Prove that the dual complex of the pair $(\mathcal X,(\mathcal X_s)_{\mathrm{red}})$ equals the dual intersection complex of the strict normal crossings divisor $\mathcal X^{\mathrm{snc}}_s$ (Nicaise and Xu, 2016, arXiv:1307.4041v2, (2.3.4), p. 5).
- Prove that if $X\cong X'\times_{C^\circ}\operatorname{Spec}K$ for a smooth proper $C^\circ$-scheme $X'$ as in [Dlt-model of a degeneration and its skeleton](../weight-functions-and-essential-skeletons/dlt-model-of-a-degeneration-and-its-skeleton.md) and $X'$ has a good minimal dlt-model over $C$, then $K_{X'}$ is semi-ample over $C^\circ$ (stated without proof in Nicaise and Xu, 2016, arXiv:1307.4041v2, proof of Theorem 2.3.6(1), p. 6).

## Sources

- Mircea Mustață and Johannes Nicaise, *Weight functions on non-Archimedean analytic spaces and the Kontsevich–Soibelman skeleton*, Algebraic Geometry 2 (2015), no. 3, 365–404 ([doi:10.14231/AG-2015-016](https://doi.org/10.14231/AG-2015-016)), Sections 3–4, Definition 4.3.1, Theorem 4.5.5, and Theorem 4.7.5, pp. 383–396.
- Johannes Nicaise and Chenyang Xu, *The essential skeleton of a degeneration of algebraic varieties*, American Journal of Mathematics 138 (2016), no. 6, 1645–1667 ([doi:10.1353/ajm.2016.0049](https://doi.org/10.1353/ajm.2016.0049)), Theorem 3.3.3 and Section 4, pp. 1656–1665.
- Johannes Nicaise and Chenyang Xu, *The essential skeleton of a degeneration of algebraic varieties*, [arXiv:1307.4041v2](https://arxiv.org/abs/1307.4041v2) (2016), read; published as American Journal of Mathematics 138 (2016), no. 6, 1645–1667, (2.2.1)–(2.3.4), pp. 4–5, Theorem 2.3.6(1) and its proof, p. 6, (3.1.2), p. 7, (3.2.2), p. 8, Proposition 3.3.2, pp. 10–11, Theorem 3.3.3, p. 11, and Corollary 3.3.5, p. 12; Theorem 3.3.3 is proved only for $X$ defined over a smooth algebraic curve, with models over the curve, and the dlt comparison in the statement above goes beyond it.
