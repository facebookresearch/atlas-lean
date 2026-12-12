# Affinoid domains and rational subdomains

An affinoid domain $V \subseteq X = \mathcal{M}(\mathcal{A})$ is a closed subset representing morphisms of $k$-affinoid spaces into $X$ with image in $V$; Weierstrass, Laurent, and rational subdomains provide explicit families.

Let $X = \mathcal{M}(\mathcal{A})$ be a $k$-affinoid space. A subset $V \subseteq X$ is an **affinoid domain** if there exists a $k$-affinoid algebra $\mathcal{A}_V$ and a bounded $k$-algebra homomorphism $\varphi : \mathcal{A} \to \mathcal{A}_V$ such that $\mathcal{M}(\varphi)$ maps $\mathcal{M}(\mathcal{A}_V)$ into $V$ and satisfies the universal property: every bounded homomorphism $\psi : \mathcal{A} \to \mathcal{B}$ into a $k$-affinoid algebra $\mathcal{B}$ whose image under $\mathcal{M}(\psi)$ lands in $V$ factors uniquely through $\varphi$.

Then $\mathcal{M}(\varphi) : \mathcal{M}(\mathcal{A}_V) \to V$ is a homeomorphism onto a compact subset of $X$. Given $f_1, \dots, f_m, g \in \mathcal{A}$ generating the unit ideal $(f_1, \dots, f_m, g) = \mathcal{A}$ and radii $r_1, \dots, r_m > 0$, the **rational domain** is

$$U\!\left(\frac{f_1}{g}, \dots, \frac{f_m}{g};\; r\right) = \left\{ x \in X : |f_i|_x \le r_i |g|_x \text{ for } 1 \le i \le m \right\},$$

represented by $\mathcal{A}\{r^{-1} T\}/(g T_1 - f_1, \dots, g T_m - f_m)$. Note that $|g|_x > 0$ automatically on this domain because $(f_1, \dots, f_m, g) = \mathcal{A}$ precludes simultaneous vanishing. Taking $g = 1$ gives a **Weierstrass domain**; intersecting inequalities $|f_i|_x \le r_i$ and $|h_j|_x \ge s_j > 0$ gives a **Laurent domain**.

## Depends on

- [$k$-affinoid algebra and Berkovich affinoid space](k-affinoid-algebra-and-strictly-affinoid-spectrum.md)

## Proof depends on

None.

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Section 2.2, Proposition 2.2.4, pp. 25–28.
- Siegfried Bosch, Ulrich Güntzer, and Reinhold Remmert, *Non-Archimedean Analysis*, Grundlehren der mathematischen Wissenschaften 261, Springer, 1984 ([doi:10.1007/978-3-642-52229-1](https://doi.org/10.1007/978-3-642-52229-1)), Section 7.2.2 and Section 7.2.3.
- Siegfried Bosch, *Lectures on Formal and Rigid Geometry*, Lecture Notes in Mathematics 2105, Springer, 2014 ([doi:10.1007/978-3-319-04417-0](https://doi.org/10.1007/978-3-319-04417-0)), Section 3.3, pp. 34–38.
