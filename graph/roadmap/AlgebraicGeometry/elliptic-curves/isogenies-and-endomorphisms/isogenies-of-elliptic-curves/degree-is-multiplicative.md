# Degrees of isogenies multiply under composition

The degree, the separable degree and the inseparable degree of a composite of nonzero isogenies are the products of those of the factors.

Let $\gamma\colon E_1\to E_2$ and $\beta\colon E_2\to E_3$ be nonzero [isogenies](isogeny-of-elliptic-curves.md) of elliptic curves over a field $k$, and $\alpha=\beta\circ\gamma$. Then $\alpha$ is a nonzero isogeny and

$$
\deg\alpha=\deg\beta\,\deg\gamma,\qquad \deg_s\alpha=\deg_s\beta\,\deg_s\gamma,\qquad \deg_i\alpha=\deg_i\beta\,\deg_i\gamma .
$$

If one factor is the zero isogeny, the composite is zero and the first formula holds with the convention $\deg 0=0$.

## Depends on

- [Isogeny of elliptic curves](isogeny-of-elliptic-curves.md)
- [Composition of isogenies](comp.md)
- [The pullback of functions along a nonzero isogeny](pullback.md)
- [Degree of a field extension](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)
- [The degree of an isogeny](degree.md)
- [In positive characteristic, every nonzero isogeny is a separable isogeny after a power of Frobenius](frobenius-factorization-of-an-isogeny.md)

## Proof depends on

- [The composite of nonzero isogenies is nonzero](comp-ne-zero.md)
- [Pullback of a composite](pullback-comp.md)
- [The function field extension of an isogeny is finite](../finite-dimensional-field-range-pullback.md)
- [Tower law for degrees of field extensions](../../../../LinearAlgebra/bases-and-dimension/tower-law.md)
- [Multiplicativity of the ordinary degree of isogenies](degree-comp.md)
- [The kernel of a nonzero isogeny has order its separable degree](kernel-order-equals-separable-degree.md)
- [Natural-valued separable degree of a field extension](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/natural-valued-separable-degree-of-a-field-exten/counting-embeddings-with-a-natural-number-conven.md)
- [Natural-valued inseparable degree of a field extension](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/natural-valued-inseparable-degree.md)
- [Tower law for natural-valued separable degrees](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/tower-law-for-separable-degrees.md)
- [Tower law for natural-valued inseparable degrees](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/tower-law-for-inseparable-degrees.md)

## Expansion

Let $\varphi\colon E\to E'$ be a nonzero isogeny over a field $k$ with algebraic closure $\bar k$, and let $\varphi^*$ denote pullback. The missing comparison identifies $\deg_s\varphi$ and $\deg_i\varphi$ from the [isogeny degree conventions](frobenius-factorization-of-an-isogeny.md) with the separable and inseparable degrees, respectively, of $\bar k(E)/\varphi^*\bar k(E')$.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021, [Lecture 5: Isogeny kernels and division polynomials](https://math.mit.edu/classes/18.783/2021/LectureNotes5.pdf), Corollary 5.10.
- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf) (numbering of the extended version), Section 9.6, the paragraph after Lemma 9.6.6.
- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer, Anna Puskás, "Ramanujan graphs in cryptography", in *Research Directions in Number Theory (Women in Numbers IV)*, Association for Women in Mathematics Series 19, Springer (2019) 1–40, [doi:10.1007/978-3-030-19478-9_1](https://doi.org/10.1007/978-3-030-19478-9_1); numbers from arXiv:1806.05709v2, Section 2.
