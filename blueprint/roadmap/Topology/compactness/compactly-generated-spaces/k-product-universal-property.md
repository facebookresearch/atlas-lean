# The k-product is a categorical product

For $X,Y,A\in\mathsf{CG}_u$, the coordinate projections induce a natural bijection

$$
\mathsf{CG}_u(A,X\times_kY)\cong\mathsf{CG}_u(A,X)\times\mathsf{CG}_u(A,Y).
$$

The inverse sends $(f,g)$ to the function $a\mapsto(f(a),g(a))$. The one-point space is terminal in $\mathsf{CG}_u$.

## Proof sketch

The ordinary product universal property gives a continuous map $A\to X\times_{\mathrm{Top}}Y$ from a pair of continuous coordinate maps. The coreflection property lifts it, on the same underlying function, to $A\to k_u(X\times_{\mathrm{Top}}Y)$. Projection recovers the pair, and equality of the two coordinates proves uniqueness. The unique map to the one-point space is continuous; that discrete space is compactly generated.

## Depends on

- [Kified product](kified-product.md)
- [Compactly generated category](compactly-generated-category.md)

## Proof depends on

- [Compact generation coreflection](compact-generation-coreflection.md)

## Sources

- R. M. Vogt, Convenient categories of topological spaces for homotopy theory, Archiv der Mathematik 22 (1971), 545–555. — [checked source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Vogt71.pdf), Theorem 2.1, pp. 548–549; Proposition 1.2 and Corollary 1.4.
