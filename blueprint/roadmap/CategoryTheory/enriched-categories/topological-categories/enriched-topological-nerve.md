# The nerve of a topological category with discrete objects

Let $\mathcal C$ be a $u$-small category enriched in $\mathsf{CG}_u$, with its object set regarded as discrete. Its topological nerve is the simplicial k-space with

$$
N_n\mathcal C=
\coprod_{x_0,\ldots,x_n}
\mathcal C(x_0,x_1)\times_k\cdots\times_k\mathcal C(x_{n-1},x_n).
$$

In degree zero this is the discrete object set. The outer faces discard the first or last arrow, the inner faces compose consecutive arrows, and degeneracies insert identity arrows. The classifying space is $B\mathcal C=|N_\bullet\mathcal C|_k$.

## Proof sketch

Finite k-products and coproducts exist. The enriched composition and identity maps make the displayed operators continuous. Associativity and the two unit laws verify the simplicial identities on each tuple summand. Realization then defines the classifying space.

## Depends on

- [Compactly generated enriched category](compactly-generated-enriched-category.md)
- [Compactly generated simplicial realization](../../../Topology/compactness/compactly-generated-spaces/compactly-generated-simplicial-realization.md)

## Proof depends on

- [Compactly generated colimits](../../../Topology/compactness/compactly-generated-spaces/compactly-generated-colimits.md)
- [K product universal property](../../../Topology/compactness/compactly-generated-spaces/k-product-universal-property.md)

## Sources

- J. P. May, Classifying spaces and fibrations, Memoirs of the American Mathematical Society 1, no. 155 (1975). — [checked source](https://www.math.uchicago.edu/~may/PAPERS/Classifying.pdf), Section 12, pp. 68–70, discrete object graphs and the categorical bar B(O,C,O).
- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May, Rings, Modules, and Algebras in Stable Homotopy Theory, Mathematical Surveys and Monographs 47, AMS, 1997. — [checked source](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), X Section 3, the nerve of a small discrete category before (3.1), p. 186, as the discrete-morphism specialization.
