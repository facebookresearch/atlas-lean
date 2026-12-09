# Tate's acyclicity theorem

For any finite covering $\mathfrak{U} = \{V_1, \dots, V_m\}$ of a $k$-affinoid space $X = \mathcal{M}(\mathcal{A})$ by affinoid domains, the augmented Čech complex of $\mathcal{O}_X$ (and of any finite $\mathcal{A}$-module) is strictly exact.

Let $X = \mathcal{M}(\mathcal{A})$ be a $k$-affinoid space and let $\mathfrak{U} = \{V_1, \dots, V_m\}$ be a finite covering of $X$ by affinoid domains ($V_1 \cup \cdots \cup V_m = X$). Because finite intersections of affinoid domains in $X$ are affinoid domains (represented by completed tensor products over $\mathcal{A}$), each intersection $V_{i_0 \dots i_q} = V_{i_0} \cap \cdots \cap V_{i_q}$ has coordinate affinoid algebra $\mathcal{A}_{V_{i_0 \dots i_q}}$. For every finitely generated $\mathcal{A}$-module $M$, the augmented alternating Čech complex

$$0 \longrightarrow M \longrightarrow \prod_{i_0} (M \otimes_{\mathcal{A}} \mathcal{A}_{V_{i_0}}) \longrightarrow \prod_{i_0 < i_1} (M \otimes_{\mathcal{A}} \mathcal{A}_{V_{i_0 i_1}}) \longrightarrow \cdots$$

is exact (and strictly exact in the category of $k$-Banach spaces). Consequently, the presheaf $V \mapsto \mathcal{A}_V$ is a sheaf $\mathcal{O}_X$ for the weak $G$-topology of finite affinoid coverings, with vanishing higher Čech cohomology $\check{H}^q(\mathfrak{U}, \mathcal{O}_X \otimes_{\mathcal{A}} M) = 0$ for all $q \ge 1$.

## Depends on

- [$k$-affinoid algebra and Berkovich affinoid space](k-affinoid-algebra-and-strictly-affinoid-spectrum.md)
- [Affinoid domains and rational subdomains](affinoid-domains-and-rational-subdomains.md)

## Proof depends on

- [Noether normalization and Noetherianity of Tate algebras](noether-normalization-and-noetherianity-of-tate-algebras.md)
- [$k$-affinoid algebra and Berkovich affinoid space](k-affinoid-algebra-and-strictly-affinoid-spectrum.md)
- [Affinoid domains and rational subdomains](affinoid-domains-and-rational-subdomains.md)

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Proposition 2.2.5, pp. 28–30.
- Siegfried Bosch, Ulrich Güntzer, and Reinhold Remmert, *Non-Archimedean Analysis*, Grundlehren der mathematischen Wissenschaften 261, Springer, 1984 ([doi:10.1007/978-3-642-52229-1](https://doi.org/10.1007/978-3-642-52229-1)), Section 8.2.1, Theorem 1, pp. 324–327.
- Siegfried Bosch, *Lectures on Formal and Rigid Geometry*, Lecture Notes in Mathematics 2105, Springer, 2014 ([doi:10.1007/978-3-319-04417-0](https://doi.org/10.1007/978-3-319-04417-0)), Section 4.3, Theorem 1, pp. 58–62.
