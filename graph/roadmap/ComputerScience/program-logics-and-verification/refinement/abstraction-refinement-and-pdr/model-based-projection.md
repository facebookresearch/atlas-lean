# Model-based projection

Fix a first-order theory $T$, disjoint finite tuples $\mathbf x$ and $\mathbf y$ of distinct variables, and a quantifier-free formula $\phi(\mathbf x,\mathbf y)$ over the signature of $T$ with no other free variables. Put $\lambda(\mathbf y)=\exists\mathbf x\,\phi(\mathbf x,\mathbf y)$. A model-based projection for $\lambda$ assigns a quantifier-free formula $P(M,\nu)$ over the signature of $T$, with free variables only in $\mathbf y$, to every pair $(M,\nu)$ in which $M$ is a model of $T$ and $\nu$ is a valuation of $\mathbf x$ and $\mathbf y$ satisfying $\phi$ in $M$. The formula $P(M,\nu)$ must hold in $M$ under the restriction of $\nu$ to $\mathbf y$. The image of $P$ must be finite, and its disjunction must be equivalent to $\lambda$ in every model of $T$ under every valuation of $\mathbf y$. The disjunction of an empty image is false.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Komuravelli, A. Gurfinkel, and S. Chaki, "SMT-based Model Checking for Recursive Programs", CAV (2014), arXiv:1405.4028v2, Section 5, p. 11, definition of model-based projection.
