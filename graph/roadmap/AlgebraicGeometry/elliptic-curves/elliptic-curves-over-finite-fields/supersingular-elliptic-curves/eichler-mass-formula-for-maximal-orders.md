# Eichler's mass formula for maximal orders over the rationals

For a maximal order in a definite quaternion algebra over $\mathbb Q$ of discriminant $D$, the reciprocals of the mass weights of its right ideal classes add up to $\varphi(D)/12$.

Let $B$ be a definite quaternion algebra over $\mathbb Q$: a central [simple](../../../../Algebra/associative-algebras/simple-and-semisimple-rings/simple-ring.md) $\mathbb Q$-algebra of dimension four for which $B\otimes_{\mathbb Q}\mathbb R$ is a division algebra. Its discriminant $D$ is the product of [the primes $\ell$ for which $B\otimes_{\mathbb Q}\mathbb Q_\ell$ is a division algebra](../../../../Algebra/associative-algebras/splitting-of-quaternion-algebras/quaternion-algebra-ramified-primes.md). Let $\mathcal O\subset B$ be a [maximal order](../../../../Algebra/not-yet-classified/order/is-maximal-order.md).

A right $\mathcal O$-ideal is a finitely generated additive subgroup $J\subset B$ that spans $B$ over $\mathbb Q$ and satisfies $J\mathcal O\subseteq J$; since $\mathcal O$ is maximal, its [right order](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/right-order.md) $\{b\in B:Jb\subseteq J\}$ is then $\mathcal O$. Two right $\mathcal O$-ideals $J$ and $J'$ lie in the same class when $J'=\alpha J$ for some $\alpha\in B^\times$, and the set $\operatorname{Cls}\mathcal O$ of these classes is finite. The left order $\mathcal O_L(J)=\{b\in B:bJ\subseteq J\}$ has a finite unit group because $B$ is definite, and the [mass weight](quaternion-ideal-mass-weight.md) of $J$ is $w_J=\#\mathcal O_L(J)^\times/2$. The weight depends only on the class of $J$. Then

$$
\sum_{[J]\in\operatorname{Cls}\mathcal O}\frac{1}{w_J}=\frac{\varphi(D)}{12},
$$

where $\varphi$ is [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md); as $D$ is a product of distinct primes, $\varphi(D)=\prod_{\ell\mid D}(\ell-1)$. When $D=p$ is prime the sum is $(p-1)/12$.

## Depends on

- [The mass weight of a quaternionic right ideal](quaternion-ideal-mass-weight.md)
- [Simplicity of a ring and its two-sided ideals](../../../../Algebra/associative-algebras/simple-and-semisimple-rings/simple-ring.md)
- [The ramified primes of the quaternion algebra $H_{a,b}$](../../../../Algebra/associative-algebras/splitting-of-quaternion-algebras/quaternion-algebra-ramified-primes.md)
- [Is Maximal Order](../../../../Algebra/not-yet-classified/order/is-maximal-order.md)
- [Right Order](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/right-order.md)
- [Euler's totient function](../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

The prerequisites still to be written are listed under Expansion.

## Expansion

Voight proves the formula by comparing two computations of the residue at $s=1$ of the zeta function $\zeta_{\mathcal O}(s)=\sum_I[\mathcal O:I]^{-s}$, the sum running over the nonzero integral right $\mathcal O$-ideals $I\subseteq\mathcal O$. A good expansion adds a page for each of the following steps.

- The Euler product of $\zeta_{\mathcal O}(s)$ and its local factors, obtained by counting the right ideals of each prime-power reduced norm in a local maximal order. For a maximal order they give $\zeta_{\mathcal O}(s)=\zeta(2s)\,\zeta(2s-1)\prod_{\ell\mid D}(1-\ell^{1-2s})$.
- The residue of this product at $s=1$, namely $(\pi^2/12)\prod_{\ell\mid D}(1-1/\ell)$, which uses $\zeta(2)=\pi^2/6$.
- The splitting of $\zeta_{\mathcal O}(s)$ into partial zeta functions, one for each class in $\operatorname{Cls}\mathcal O$, each expressed through the nonzero elements of $J^{-1}$, counted up to the units of $\mathcal O_L(J)$.
- The residue $\pi^2/(w_JD)$ of the partial zeta function of the class of $J$. It comes from counting the points of $J$, viewed as a lattice in $B\otimes_{\mathbb Q}\mathbb R\cong\mathbb R^4$, in large balls, together with the covolume $D/4$ of $\mathcal O$.

Comparing the two residues gives the formula.

## Sources

- John Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), [doi:10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4); numbers from the author's corrected edition v.1.0.7u, [author's copy](https://jvoight.github.io/quat-book.pdf), Theorem 25.1.1, p. 403; §25.3, (25.3.1)–(25.3.14), Proposition 25.3.11 and Theorem 25.3.15, pp. 408–410 (an overview whose proofs are given in Chapter 26, Theorem 26.4.9, Corollary 26.4.11 and §26.5); Theorem 17.1.1, p. 270, which shows that the class set is finite; Definition 17.3.4, p. 273, defines the class set with invertible ideals, and Proposition 16.1.2, p. 251, and Corollary 17.2.3, p. 272, make every right ideal of a maximal order invertible, so the two class sets agree; Lemma 17.4.13, p. 275, whose map sends each class to the type of the left orders of its ideals.
