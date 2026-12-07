# The Euclidean Hodge star in an oriented orthonormal coframe

Let $E=\mathbb R^n$ have its standard metric and orientation. Apply the algebraic Hodge star to $M=E^*$, with the **dual** Euclidean metric. If $\theta^1,\ldots,\theta^n$ is a positively oriented orthonormal coframe, take $v:\bigwedge^n E^*\to\mathbb R$ to send $\omega=\theta^1\wedge\cdots\wedge\theta^n$ to $1$. For an increasing $k$-subset $I$ of $\{1,\ldots,n\}$, write $\theta^I$ for its ordered wedge and $I^c$ for its increasing complement. Then

$$
\star\theta^I=\varepsilon_I\theta^{I^c},\qquad \varepsilon_I=\operatorname{sgn}(I,I^c),
$$

where the sign belongs to the permutation listing $I$ first and $I^c$ second. Consequently $\star 1=\omega$, $\star\omega=1$, and for all $\alpha,\beta\in\bigwedge^k E^*$ one has $\alpha\wedge\star\beta=\langle\alpha,\beta\rangle_k\,\omega$.

## Proof

In each degree the ordered coframe wedges are orthonormal: their Gram determinants are $1$ on equal indices and $0$ otherwise. In degree $n-k$, the coefficient of $\star\theta^I$ on $\theta^J$ is therefore $v(\theta^I\wedge\theta^J)$ by the algebraic pairing identity. It vanishes unless $J=I^c$, in which case it is $\varepsilon_I$. Testing the resulting formula on two basis wedges in degree $k$ and extending bilinearly gives the last identity. The empty wedge is $1$, including when $n=0$.

## Which star gives the cross product?

For $n\geq1$ let $z$ be the vector determined by $\langle z,y\rangle=\omega(x_1,\ldots,x_{n-1},y)$. Write $x^\flat=\langle x,-\rangle$ and $\alpha=x_1^\flat\wedge\cdots\wedge x_{n-1}^\flat$. Then $z^\flat=\star\alpha$: the coefficient on each coframe vector $\theta^j$ is the coefficient of $\omega$ in $\alpha\wedge\theta^j$. The order matters because listing $I^c$ first instead of $I$ introduces $(-1)^{k(n-k)}$ in degree $k$. Thus on degree $n-1$ the inverse star gives $(-1)^{n-1}z^\flat$. In the positive plane $\star\theta^1=\theta^2$ but $\star^{-1}\theta^1=-\theta^2$. On a top wedge the inverse and forward stars agree: both return its signed volume coefficient.

## Expansion

Statement prerequisites:

- [The Hodge star of a perfect bilinear form](hodge-star-of-a-perfect-bilinear-form.md)

Proof prerequisites:

- [The determinant pairing on simple wedges](determinant-pairing-on-simple-wedges.md)

## Sources

- Reyer Sjamaar, *Manifolds and Differential Forms*, revised 2017, [§2.4, pp. 24–25](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=30) and [Exercise 2.17(i), (iii), p. 29](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=35).
- Frédéric Paulin, *Cours d’agrégation : algèbre et géométrie euclidienne et hermitienne* (2025–26), [§1.11, (23), and Exercise E.20 B(3)–(5)](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=56). The exercise uses vectors (alternating forms on the dual); its inverse-star cross product needs the sign above with the last-slot convention (23).
