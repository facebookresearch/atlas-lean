# Existence of finite tropical bases

Every ideal $I \subseteq K[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ over a valued field admits a finite generating set $\{f_1, \dots, f_r\} \subseteq I$ whose tropical hypersurfaces intersect to $\operatorname{trop}(V(I))$.

Let $(K, v)$ be a valued field (passing to an algebraically closed extension with nontrivial valuation if necessary) and let $I \subseteq K[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ be an ideal. A finite generating set $\mathcal{T} = \{f_1, \dots, f_r\} \subseteq I$ is a **tropical basis** of $I$ if

$$\operatorname{trop}(V(I)) = \bigcap_{i=1}^r \operatorname{trop}(V(f_i)).$$

**Theorem.** Every ideal $I \subseteq K[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ admits a finite tropical basis. Although an arbitrary finite generating set of $I$ need not be a tropical basis (since cancellation of leading terms can produce new polynomials in $I$), finiteness of the Gröbner complex $\Sigma(I_{\mathrm{proj}})$ implies that only finitely many cells fail to lie in $\operatorname{trop}(V(I))$, and adjoining one witness polynomial $f_C \in I$ whose initial form is a monomial for each such cell $C$ produces a finite tropical basis.

## Depends on

- [Tropicalization of an ideal of Laurent polynomials](../../varieties-and-projective-geometry/tropical-varieties/tropical-variety.md)
- [Gröbner complex of a homogeneous ideal over a valued field](grobner-complex-over-a-valued-field.md)

## Proof depends on

- [Gröbner complex of a homogeneous ideal over a valued field](grobner-complex-over-a-valued-field.md)
- [Initial-ideal characterization of tropical varieties](monomial-free-initial-ideal-characterization-of-tropicalization.md)

## Sources

- Tristram Bogart, Anders N. Jensen, David Speyer, Bernd Sturmfels, and Rekha R. Thomas, *Computing tropical varieties*, Journal of Symbolic Computation 42 (2007), no. 1–2, 54–73 ([doi:10.1016/j.jsc.2006.02.004](https://doi.org/10.1016/j.jsc.2006.02.004)), Theorem 2.9, pp. 58–60.
- Diane Maclagan and Bernd Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in Mathematics 161, American Mathematical Society, 2015 ([doi:10.1090/gsm/161](https://doi.org/10.1090/gsm/161)), Theorem 2.6.6, pp. 86–88.
