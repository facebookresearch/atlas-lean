# Berkovich analytification of a scheme of locally finite type

The Berkovich analytification $X^{\mathrm{an}}$ of a $k$-scheme $X$ locally of finite type is the good $k$-analytic space (strictly $k$-analytic when $k$ is nontrivially valued) representing locally ringed morphisms from good $k$-analytic spaces to $X$.

Let $(k, |\cdot|)$ be a complete non-Archimedean valued field and let $X$ be a scheme locally of finite type over $k$. As a set, the **Berkovich analytification** $X^{\mathrm{an}}$ consists of pairs $(x, |\cdot|_x)$ where $x \in X$ is a scheme-theoretic point and $|\cdot|_x$ is a multiplicative absolute value on the residue field $\kappa(x)$ extending $|\cdot|$ on $k$.

The forgetful map $\pi : X^{\mathrm{an}} \to X$ sends $(x, |\cdot|_x) \mapsto x$. For an affine open $U = \operatorname{Spec}(B) \subseteq X$, $\pi^{-1}(U)$ identifies with the set of multiplicative seminorms on $B$ extending $|\cdot|$ on $k$, given the weakest topology making $y \mapsto |f|_y$ continuous for all $f \in B$; gluing over an affine open cover of $X$ equips $X^{\mathrm{an}}$ with the structure of a good $k$-analytic space (strictly $k$-analytic when $|k^\times| \neq \{1\}$) together with a morphism of locally ringed spaces $\pi : (X^{\mathrm{an}}, \mathcal{O}_{X^{\mathrm{an}}}) \to (X, \mathcal{O}_X)$.

The pair $(X^{\mathrm{an}}, \pi)$ satisfies the universal property: for every good $k$-analytic space $Y$ (and for every $k$-analytic space $Y$ using locally $G$-ringed morphisms), composition with $\pi$ induces a bijection

$$\operatorname{Hom}_{k\text{-An}}(Y, X^{\mathrm{an}}) \xrightarrow{\;\sim\;} \operatorname{Hom}_{\mathrm{LRS}/k}(Y, X).$$

## Depends on

- [Berkovich spectrum of a Banach algebra](berkovich-spectrum.md)
- [Berkovich $k$-analytic space](berkovich-analytic-space.md)

## Proof depends on

None.

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Section 3.4, Theorem 3.4.1, pp. 58–60.
- Vladimir G. Berkovich, *Étale cohomology for non-Archimedean analytic spaces*, Publications Mathématiques de l'IHÉS 78 (1993), 5–161 ([doi:10.1007/BF02712916](https://doi.org/10.1007/BF02712916)), Section 2.6, pp. 51–53.
- Michael Temkin, *Introduction to Berkovich Analytic Spaces*, in *Berkovich Spaces and Applications*, Lecture Notes in Mathematics 2119, Springer, 2015, pp. 3–66 ([doi:10.1007/978-3-319-11029-5_1](https://doi.org/10.1007/978-3-319-11029-5_1)), Section 4.3, pp. 37–39.
