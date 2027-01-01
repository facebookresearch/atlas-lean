# Completed residue field of a point of the Berkovich spectrum

Let $(A, \|\cdot\|)$ be a nonzero non-Archimedean $k$-Banach algebra over a complete non-Archimedean field $(k, |\cdot|)$, and let $\mathcal{M}(A)$ be its [Berkovich spectrum](berkovich-spectrum.md). For a point $x \in \mathcal{M}(A)$ with [kernel](kernel-of-a-point-of-the-berkovich-spectrum.md) $\mathfrak{p}_x = \{f \in A : |f|_x = 0\}$, the seminorm $|\cdot|_x$ determines a multiplicative absolute value on the fraction field $\operatorname{Frac}(A / \mathfrak{p}_x)$, and its completion $\mathcal{H}(x)$, the **completed residue field** at $x$, together with a bounded evaluation character $\chi_x : A \to \mathcal{H}(x)$.

## Depends on

- [Berkovich spectrum of a Banach algebra](berkovich-spectrum.md)
- [Kernel of a point of the Berkovich spectrum](kernel-of-a-point-of-the-berkovich-spectrum.md)
- [An ideal is prime if and only if its quotient ring is an integral domain](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal-iff-quotient-domain.md): $A/\mathfrak p_x$ is an integral domain.
- [The canonical map into the field of fractions is injective](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/embedding-in-the-fraction-field.md): $A/\mathfrak p_x$ embeds in its fraction field.
- [The separated space of Cauchy filters](../../../../Topology/uniform-spaces/hausdorff-completion-by-cauchy-filters/the-separated-space-of-cauchy-filters.md): the completion.

## Proof depends on

- A valuation vanishing on an ideal induces a valuation on the quotient ring, whose support is zero when the ideal is the support (Mathlib, `Valuation.onQuot`, `Valuation.supp_quot_supp`).
- A valuation whose support meets no element of a multiplicative set extends to the localization at that set, in particular from a domain to its fraction field (Mathlib, `Valuation.extendToLocalization`).
- The completion of a field with an absolute value is a field, to which the absolute value extends (plain text).

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Section 1.2 (definition preceding Theorem 1.2.1), pp. 12–14.
- Michael Temkin, *Introduction to Berkovich Analytic Spaces*, in *Berkovich Spaces and Applications*, Lecture Notes in Mathematics 2119, Springer, 2015, pp. 3–66 ([doi:10.1007/978-3-319-11029-5_1](https://doi.org/10.1007/978-3-319-11029-5_1)), Section 2.1, pp. 7–10.
