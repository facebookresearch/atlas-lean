# The augmentation-fixed polynomial path algebra

Let $E$ be an integer-graded commutative rational cochain algebra with a specified augmentation $\epsilon:E\to\mathbb Q$. Write $\Omega_1=\mathbb Q[t,dt]$ for the polynomial forms on the interval, with $d(t)=dt$ and $d(dt)=0$. Define

$$
P_\epsilon(E)=(E\otimes\Omega_1)\times_{\Omega_1}\mathbb Q,
$$

using $\epsilon\otimes 1$ and the inclusion of constant forms. As a cochain complex, $P_\epsilon(E)$ is $\mathbb Q\oplus(\ker\epsilon\otimes\Omega_1)$, with the algebra structure from the pullback. Its augmentation is the constant component. The constant-path map $E\to P_\epsilon(E)$ and both evaluations $P_\epsilon(E)\to E$ preserve augmentations. Thus the augmentation of a path is constant throughout the interval, rather than merely equal at the two endpoints.

## Construction

The unit splits $\epsilon$ as a cochain map. In the corresponding splitting of $E\otimes\Omega_1$, the map $\epsilon\otimes 1$ is the identity on the scalar copy of $\Omega_1$ and zero on $\ker\epsilon\otimes\Omega_1$. Restricting the first summand to constant forms gives the displayed decomposition. The maps are restrictions of tensor-product maps and respect both the product and the differential. The construction is natural in augmentation-preserving maps of $E$.

With Halperin's order of tensor factors, this is the augmented algebra $[\Lambda(t,dt)\otimes\ker\epsilon]\oplus\mathbb Q$ in the proof of (11.20). The graded symmetry identifies his inclusion and evaluations with the maps above. Halperin's grading convention is nonnegative. For arbitrary integer grading, use the same polynomial interval tensor construction on unbounded cochain algebras and the same splitting by the unit; neither the pullback nor the splitting uses a lower bound on the grading.

## Depends on

- [Integer-graded commutative cochain algebras](../../algebra-and-generators/integer-graded-commutative-cochain-algebra.md)
- [The graded tensor product of cochain algebras](../../cylinders-and-contractible-pairs/graded-tensor-cochain-algebra.md)
- [Rational polynomial forms on a standard simplex](../simplex-forms/rational-simplex-form-algebra.md)

## Sources

- Stephen Halperin, [*Lectures on minimal models*](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf#page=144), Mémoires de la SMF (N.S.) 9–10 (1983), (11.19)–(11.20), p. 141, for the specified maps and the augmented algebra for based homotopies; Chapter 0, p. 9, for the nonnegative grading convention.
- Vladimir Hinich, [*Homological algebra of homotopy algebras*](https://doi.org/10.1080/00927879708826055), Communications in Algebra 25 (1997), 3291–3323, §§1.1, 4.8.1–4.8.2 ([author text](https://arxiv.org/abs/q-alg/9702015)), for the polynomial forms and their tensor with an algebra in unbounded complexes, here for the commutative operad over $\mathbb Q$.
