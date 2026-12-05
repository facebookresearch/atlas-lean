# The augmentation-fixed polynomial path algebra

Let $E$ be an integer-graded commutative rational cochain algebra with a specified augmentation $\epsilon:E\to\mathbb Q$. Write $\Omega_1=\mathbb Q[t,dt]$ for the polynomial forms on the interval, with $d(t)=dt$ and $d(dt)=0$. Define

$$
P_\epsilon(E)=(E\otimes\Omega_1)\times_{\Omega_1}\mathbb Q,
$$

using $\epsilon\otimes 1$ and the inclusion of constant forms. As a cochain complex, $P_\epsilon(E)$ is $\mathbb Q\oplus(\ker\epsilon\otimes\Omega_1)$, with the algebra structure from the pullback. Its augmentation is the constant component. The constant-path map $E\to P_\epsilon(E)$ and both evaluations $P_\epsilon(E)\to E$ preserve augmentations. Thus the augmentation of a path is constant throughout the interval, rather than merely equal at the two endpoints.

## Construction

The unit splits $\epsilon$ as a cochain map. In the corresponding splitting of $E\otimes\Omega_1$, the map $\epsilon\otimes 1$ is the identity on the scalar copy of $\Omega_1$ and zero on $\ker\epsilon\otimes\Omega_1$. Restricting the first summand to constant forms gives the displayed decomposition. The maps are restrictions of tensor-product maps and respect both the product and the differential. The construction is natural in augmentation-preserving maps of $E$.

## Depends on

- [Integer-graded commutative cochain algebras](../../algebra-and-generators/integer-graded-commutative-cochain-algebra.md)
- [The graded tensor product of cochain algebras](../../cylinders-and-contractible-pairs/graded-tensor-cochain-algebra.md)
- [Rational polynomial forms on a standard simplex](../simplex-forms/rational-simplex-form-algebra.md)

## Sources

- Dennis Sullivan, [*Infinitesimal computations in topology*](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Publications Mathématiques de l’IHÉS 47 (1977), 269–331, §3, pp. 283–285, for polynomial interval homotopies and relative homotopy. Requiring the augmented path to be constant is the displayed pullback specialization.
- Stephen Halperin, [*Lectures on minimal models*](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Mémoires de la SMF (N.S.) 9–10 (1983), §5, Definition 5.9 and the relative-homotopy comparison, and §13.1 for the polynomial simplex algebra.
