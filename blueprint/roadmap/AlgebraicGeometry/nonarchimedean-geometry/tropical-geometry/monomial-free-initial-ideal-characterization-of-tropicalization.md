# Initial-ideal characterization of tropical varieties

For an ideal $I \subseteq K[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ over an algebraically closed nontrivially valued field $(K, v)$, the tropical variety $\operatorname{trop}(V(I))$ equals the closure of $\{w \in \Gamma_v^n : \operatorname{in}_w(I) \neq \langle 1 \rangle\}$.

Let $(K, v)$ be an algebraically closed field with a nontrivial valuation $v : K \to \mathbb{R} \cup \{\infty\}$ and value group $\Gamma_v = v(K^\times)$, and let $I \subseteq K[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$ be an ideal with vanishing locus $X = V(I) \subseteq (K^\times)^n$. Then the following three subsets of $\mathbb{R}^n$ coincide:

1. the algebraic tropicalization $\operatorname{trop}(I) = \bigcap_{f \in I \setminus \{0\}} \operatorname{trop}(V(f))$;
2. the Euclidean closure of the monomial-free initial-ideal locus $\{ w \in \Gamma_v^n : \operatorname{in}_w(I) \neq \langle 1 \rangle \}$;
3. the Euclidean closure of the coordinatewise valuations $\{ (v(y_1), \dots, v(y_n)) : y \in V(I) \subseteq (K^\times)^n \}$.

Moreover, if $X$ is irreducible and $w \in \Gamma_v^n$ satisfies $\operatorname{in}_w(I) \neq \langle 1 \rangle$, then the set of points $y \in V(I)$ with $v(y) = w$ is Zariski-dense in $X$ (Payne's density refinement).

## Depends on

- [Initial forms and initial ideals over a valued field](initial-form-and-initial-ideal-over-valued-field.md)
- [Fundamental Theorem of Tropical Algebraic Geometry](../../varieties-and-projective-geometry/tropical-varieties/tropical-variety-eq-closure-valuations-o.md)

## Proof depends on

- [Initial forms and initial ideals over a valued field](initial-form-and-initial-ideal-over-valued-field.md)
- [Kapranov's theorem](../../varieties-and-projective-geometry/tropical-varieties/tropical-hypersurface-eq-closure-valuati.md)
- [Fundamental Theorem of Tropical Algebraic Geometry](../../varieties-and-projective-geometry/tropical-varieties/tropical-variety-eq-closure-valuations-o.md)

## Sources

- Diane Maclagan and Bernd Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in Mathematics 161, American Mathematical Society, 2015 ([doi:10.1090/gsm/161](https://doi.org/10.1090/gsm/161)), Theorem 3.2.3 (Fundamental Theorem of Tropical Algebraic Geometry), pp. 103–109.
- Sam Payne, *Fibers of tropicalization*, Mathematische Zeitschrift 262 (2009), no. 2, 301–311 ([doi:10.1007/s00209-008-0374-x](https://doi.org/10.1007/s00209-008-0374-x)), Theorem 1.1, pp. 301–303.
