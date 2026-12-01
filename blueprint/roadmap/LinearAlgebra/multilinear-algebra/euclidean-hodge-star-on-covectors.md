# The Euclidean Hodge star in an oriented orthonormal coframe

Let $E=\mathbb R^n$ have its standard metric and orientation. Apply the algebraic Hodge star to $M=E^*$, with the **dual** Euclidean metric. If $\theta^1,\ldots,\theta^n$ is a positively oriented orthonormal coframe, take $v:\bigwedge^n E^*\to\mathbb R$ to send $\omega=\theta^1\wedge\cdots\wedge\theta^n$ to $1$. For an increasing $k$-subset $I$ of $\{1,\ldots,n\}$, write $\theta^I$ for its ordered wedge and $I^c$ for its increasing complement. Then

$$
\star\theta^I=\varepsilon_I\theta^{I^c},\qquad \varepsilon_I=\operatorname{sgn}(I,I^c),
$$

where the sign belongs to the permutation listing $I$ first and $I^c$ second. Consequently $\star 1=\omega$, $\star\omega=1$, and for all $\alpha,\beta\in\bigwedge^k E^*$ one has $\alpha\wedge\star\beta=\langle\alpha,\beta\rangle_k\,\omega$.

## Proof

In each degree the ordered coframe wedges are orthonormal: their Gram determinants are $1$ on equal indices and $0$ otherwise. In degree $n-k$, the coefficient of $\star\theta^I$ on $\theta^J$ is therefore $v(\theta^I\wedge\theta^J)$ by the algebraic pairing identity. It vanishes unless $J=I^c$, in which case it is $\varepsilon_I$. Testing the resulting formula on two basis wedges in degree $k$ and extending bilinearly gives the last identity. The empty wedge is $1$, including when $n=0$.

## Depends on

- [The Hodge star of a perfect bilinear form](hodge-star-of-a-perfect-bilinear-form.md)

## Proof depends on

- [The determinant pairing on simple wedges](determinant-pairing-on-simple-wedges.md)

## Sources

- Reyer Sjamaar, *Manifolds and Differential Forms*, revised 2017, [§2.4, pp. 24–25](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=30) and [Exercise 2.17(i), (iii), p. 29](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=35).
