# Proper composite binary loss

Let $\ell$ be a binary probability loss and let $\psi:[0,1]\to V$ be an invertible link onto $V=\psi([0,1])$. The composite loss $\lambda=\ell^\psi$ assigns to label $y\in\{-1,1\}$ and prediction $v\in V$ the value

$$
\lambda_y(v)=\ell_y\bigl(\psi^{-1}(v)\bigr).
$$

It is **proper composite** with respect to $\psi$ if $\ell$ is proper. Equivalently, the conditional risk $L^\psi$ of $\lambda$ satisfies

$$
L^\psi(\eta,\psi(\eta))\le L^\psi(\eta,v)\qquad(\eta\in[0,1],\ v\in V).
$$

## Depends on

- [Conditional risk of a binary loss](conditional-risk-of-a-binary-loss.md)
- [Proper and strictly proper losses for binary probability estimates](proper-binary-probability-loss.md)
- [Link for binary probability estimates](binary-probability-link.md)

## Proof depends on

None.

## Sources

- M. D. Reid and R. C. Williamson, [*Composite Binary Losses*](https://jmlr.org/papers/volume11/reid10a/reid10a.pdf), Journal of Machine Learning Research 11 (2010), §§4–4.1, equation (8) and the definition of proper composite loss, p. 2396.
