# $k$-affinoid algebra and Berkovich affinoid space

A $k$-affinoid algebra is a non-Archimedean $k$-Banach algebra admitting an admissible epimorphism from a generalized Tate algebra $k\{r^{-1} T\}$, and its Berkovich spectrum $\mathcal{M}(\mathcal{A})$ is a $k$-affinoid space.

Let $(k, |\cdot|)$ be a complete non-Archimedean valued field. A non-Archimedean $k$-Banach algebra $(\mathcal{A}, \|\cdot\|)$ is a **$k$-affinoid algebra** if there exist an integer $n \ge 0$, a polyradius $r = (r_1, \dots, r_n) \in \mathbb{R}_{>0}^n$, and a surjective bounded $k$-algebra homomorphism $\pi : k\{r^{-1} T\} \twoheadrightarrow \mathcal{A}$ that is **admissible**, meaning the norm $\|\cdot\|$ on $\mathcal{A}$ is equivalent to the residue seminorm

$$\|a\|_{\mathrm{res}} = \inf\{\|f\|_r : f \in k\{r^{-1} T\},\; \pi(f) = a\}.$$

It is **strictly $k$-affinoid** if one may choose $r = (1, \dots, 1)$, i.e., an admissible epimorphism $T_n(k) \twoheadrightarrow \mathcal{A}$. When the valuation on $k$ is nontrivial, every $k$-algebra homomorphism between strictly $k$-affinoid algebras is automatically continuous (bounded), and all admissible residue norms on a strictly $k$-affinoid algebra $\mathcal{A}$ are equivalent, so its topology and Berkovich spectrum $\mathcal{M}(\mathcal{A})$ depend only on its $k$-algebra structure (whereas over a trivially valued field $k$, the equivalence class of the Banach norm is part of the data, e.g., $k\{T\}$ and $k\{r^{-1} T\}$ with $r > 1$ are both $k[T]$ as algebras). The pair $(\mathcal{M}(\mathcal{A}), \mathcal{A})$ is a **$k$-affinoid space**.

## Depends on

- [Non-Archimedean Banach algebra](nonarchimedean-banach-algebra.md)
- [Berkovich spectrum of a Banach algebra](berkovich-spectrum.md)
- [Tate algebra and generalized polyradius Gauss norm](tate-algebra-and-gauss-norm.md)

## Proof depends on

None.

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Section 2.1, pp. 21–24.
- Siegfried Bosch, Ulrich Güntzer, and Reinhold Remmert, *Non-Archimedean Analysis*, Grundlehren der mathematischen Wissenschaften 261, Springer, 1984 ([doi:10.1007/978-3-642-52229-1](https://doi.org/10.1007/978-3-642-52229-1)), Section 6.1.1 Definition 1 and Section 6.1.3 Theorem 1.
- Siegfried Bosch, *Lectures on Formal and Rigid Geometry*, Lecture Notes in Mathematics 2105, Springer, 2014 ([doi:10.1007/978-3-319-04417-0](https://doi.org/10.1007/978-3-319-04417-0)), Section 3.1, Definition 1 and Proposition 3, pp. 24–27.
