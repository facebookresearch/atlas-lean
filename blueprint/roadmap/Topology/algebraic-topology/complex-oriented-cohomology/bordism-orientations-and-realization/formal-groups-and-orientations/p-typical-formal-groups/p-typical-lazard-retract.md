# The split p-typical Lazard coefficient map

Fix a prime $p$. Cartier p-typification induces an idempotent graded ring
endomorphism $\epsilon_p$ of $L_{(p)}$. Let $V$ be its image, and write
$\pi_p:L_{(p)}\to V$ for its corestriction and $i_p:V\hookrightarrow L_{(p)}$
for the inclusion. Then $\pi_pi_p=\mathrm{id}_V$, and

$$
V\cong\mathbb Z_{(p)}[v_1,v_2,\ldots],\qquad |v_r|=2(p^r-1).
$$

The law over $V$ is universal for $p$-typical formal group laws over
commutative $\mathbb Z_{(p)}$-algebras: coefficient specialization along
$V\to R$ gives a bijection with such laws. Rationally,
$V\otimes\mathbb Q=\mathbb Q[\ell_1,\ell_2,\ldots]$, where $\ell_r$ is the
coefficient of $x^{p^r}$ in the universal logarithm and $\ell_0=1$.

## Proof sketch

The classifying map of the p-typified universal law is $\epsilon_p$.
Its action on rational logarithm coordinates retains $m_{p^r-1}$ and
kills the other $m_j$. Since p-typification fixes a p-typical law, this
map is idempotent over $L_{(p)}$ itself.

The inclusion and projection of its image induce split maps on the
indecomposable quotients. Each positive homogeneous component of $QL_{(p)}$
is free of rank one. The rational action above implies that the image
component has rank one in degree $2(p^r-1)$ and zero in other degrees;
because it is a direct summand, it is respectively free of rank one or
zero over $\mathbb Z_{(p)}$. Choose homogeneous lifts $v_r$ of these basis
classes. Induction on degree shows that these lifts generate $V$: the
remainder after removing its indecomposable class is a sum of products of
strictly lower positive degrees. This gives a surjection from the
displayed polynomial ring. Rational logarithm coordinates make that
surjection injective after tensoring with $\mathbb Q$. Its source is
torsion free, so its integral kernel is zero.

If a law over $R$ is classified by $\theta:L_{(p)}\to R$, p-typification
fixes it exactly when $\theta\epsilon_p=\theta$. Such maps factor uniquely
through $\pi_p$. This proves the stated universal property for torsion
coefficient rings as well.

## Depends on

- [Lazard ring](../../../lazard-ring.md)
- [p-typical formal group laws](../../../p-typical-formal-groups.md)

## Proof depends on

- [Cartier p-typification by a strict coordinate change](cartier-p-typification.md)
- [Polynomiality of the Lazard ring](../lazard-ring-polynomiality.md)
- [The Lazard indecomposables are free of rank one in every weight](../lazard-integral-indecomposables.md)
- [Rational logarithm coordinates on the Lazard ring](../lazard-rational-logarithm-coefficients.md)
- [The Lazard coefficient quotient represents formal group laws](../lazard-universal-property.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, Theorem A2.1.25 and its idempotent-image proof, p. 349; the integral indecomposable argument in A2.1.10–13, pp. 344–345.
