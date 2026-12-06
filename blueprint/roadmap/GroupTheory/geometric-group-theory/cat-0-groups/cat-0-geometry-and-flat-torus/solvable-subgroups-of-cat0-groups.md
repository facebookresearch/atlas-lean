# Abelian and solvable subgroups of CAT(0) groups

Every abelian subgroup of a $\mathrm{CAT}(0)$ group is finitely generated and undistorted, and every virtually solvable subgroup of a $\mathrm{CAT}(0)$ group is virtually finitely generated abelian; in particular, no torsion-free non-abelian nilpotent group (such as the Heisenberg group) and no Baumslag–Solitar group $\mathrm{BS}(p, q)$ with nonzero $|p| \ne |q|$ embeds in a $\mathrm{CAT}(0)$ group.

**Theorem (Bridson–Haefliger, Corollary II.7.6 and Theorem II.7.8).** Let $\Gamma$ be a $\mathrm{CAT}(0)$ group acting properly discontinuously and cocompactly by isometries on a proper $\mathrm{CAT}(0)$ space $X$.

1. Every abelian subgroup $A \le \Gamma$ is finitely generated (hence virtually $\mathbb{Z}^n$ for some $n \ge 0$) and quasi-isometrically embedded (undistorted) in $\Gamma$.
2. Every solvable (more generally, virtually solvable) subgroup $H \le \Gamma$ is virtually finitely generated abelian (contains a finite-index subgroup isomorphic to $\mathbb{Z}^n$).
3. Consequently, no nilpotent group that fails to be virtually abelian (in particular, no torsion-free non-abelian nilpotent group such as the discrete Heisenberg group $H_3(\mathbb{Z})$) and no Baumslag–Solitar group $\mathrm{BS}(p, q) = \langle a, t \mid t a^p t^{-1} = a^q \rangle$ with $p, q \in \mathbb{Z} \setminus \{0\}$ and $|p| \ne |q|$ can embed as a subgroup of a $\mathrm{CAT}(0)$ group.

**Proof outline.** For (1), properness and cocompactness of $\Gamma \curvearrowright X$ yield a uniform positive lower bound on translation lengths of infinite-order elements of $\Gamma$ and bound the rank $n$ of any discrete free abelian subgroup $\mathbb{Z}^n \le \Gamma$ (since every closed ball of fixed radius in $X$ contains uniformly boundedly many orbit points, whereas a discrete lattice in $\mathbb{E}^n$ packs $2^n$ points in a unit cube), forcing every abelian subgroup $A \le \Gamma$ to be finitely generated (Bridson–Haefliger, Proposition II.7.5 and Corollary II.7.6). For (2), proceed by induction on the derived length of a solvable subgroup $H \le \Gamma$: the last nontrivial derived subgroup $A = H^{(k)}$ is abelian, hence finitely generated and virtually free abelian $\mathbb{Z}^r$ by (1), and is normalized by $H$. By the Flat Torus Theorem (Theorem II.7.1(4)–(5)), $H$ preserves $\operatorname{Min}(A) \cong Y \times \mathbb{E}^r$, inducing an action of $H/A$ on the quotient flat structure with finite-index centralizer and reducing via the virtual direct-factor splitting (Bridson–Haefliger, Theorem II.7.8) to a solvable subgroup of smaller derived length. For (3), the central element of $H_3(\mathbb{Z})$ is quadratically distorted (contradicting undistortedness of $\mathbb{Z}$ subgroups), and in $\mathrm{BS}(p, q)$ ($p, q \ne 0$, $|p| \ne |q|$) the relation $t a^p t^{-1} = a^q$ forces $|p| \cdot \ell(a) = |q| \cdot \ell(a)$, contradicting positivity of the translation length $\ell(a) > 0$.

## Depends on

- [CAT(0) groups](cat0-group-definition.md)
- [Basic algebraic and algorithmic properties of CAT(0) groups](cat0-group-basic-properties.md)
- [Flat Torus theorem for CAT(0) spaces](flat-torus-theorem.md)
- [Solvable group](../../../soluble-finite-groups/solvable-group.md)
- [Nilpotent group](../../../commutators-and-engel-conditions/nilpotent-group.md)

## Proof depends on

- [Basic algebraic and algorithmic properties of CAT(0) groups](cat0-group-basic-properties.md)
- [Flat Torus theorem for CAT(0) spaces](flat-torus-theorem.md)
- [Abelian group](../../../group-basics/abelian-group.md)

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter II.7, Proposition II.7.5, Corollary II.7.6, and Theorem II.7.8.
