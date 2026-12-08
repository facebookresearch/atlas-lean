# Endpoint evaluation of an augmentation-fixed polynomial path

For an augmented commutative rational cochain algebra $(E,\epsilon)$, each endpoint $e_i:P_\epsilon(E)\to E$, $i\in\{0,1\}$, is a degreewise surjective quasi-isomorphism. Its kernel is the cochain complex $\ker\epsilon\otimes\ker(\operatorname{ev}_i:\Omega_1\to\mathbb Q)$. The pair $(e_0,e_1)$ is degreewise surjective onto $E\times_{\mathbb Q}E$, and constant inclusion gives a quasi-isomorphism $E\to P_\epsilon(E)$ factoring the diagonal of $E$ over $\mathbb Q$. The conclusion holds in every integer degree.

## Proof sketch

Write $I=\ker\epsilon$. Under the unit splittings $P_\epsilon(E)=\mathbb Q\oplus(I\otimes\Omega_1)$ and $E=\mathbb Q\oplus I$, each $e_i$ is the identity on scalars and $1\otimes\operatorname{ev}_i$ on the ideal summand. Constant paths split each endpoint, and its kernel is the indicated tensor complex. Halperin uses the endpoint acyclic-ideal argument on this fixed-augmentation algebra. It is the kernel of interval evaluation that is contracted; $I$ itself need not be acyclic.

In all integer degrees the ideal map is the polynomial evaluation of Fiorenza–Manetti applied to the cochain complex $I$ with zero Lie bracket. Their surjective quasi-isomorphism is a statement about the same underlying cochain map. Explicitly, put $s=t-i$ and define $h(s^m)=0$ for $m\geq 1$ and $h(s^r\,ds)=s^{r+1}/(r+1)$ for $r\geq 0$ on $\ker\operatorname{ev}_i$. Then $dh+hd=1$ on that ideal. The map $k\otimes\eta\mapsto(-1)^{|k|}k\otimes h(\eta)$ contracts $I\otimes\ker\operatorname{ev}_i$: the two terms differentiating $k$ cancel, independently of its degree. The endpoint quasi-isomorphism makes its right inverse, constant inclusion, a quasi-isomorphism as well.

For the pair, the restriction to $\partial\Delta[1]$ is precisely $(\operatorname{ev}_0,\operatorname{ev}_1):\Omega_1\to\mathbb Q\times\mathbb Q$ and is degreewise surjective by polynomial boundary extension. Under $E\times_{\mathbb Q}E=\mathbb Q\oplus(I\oplus I)$ on underlying complexes, the actual pair of evaluations is the identity on the common scalar and the tensor of that restriction with $I$. This is surjective in each total degree. In coordinates a homogeneous pair $(a,b)$ of equal augmentation lifts to $(1-t)a+tb$, which has that constant augmentation. Constant inclusion followed by the pair is the diagonal; the pair is not asserted to be a quasi-isomorphism.

## Depends on

- [The augmentation-fixed polynomial path algebra](augmentation-fixed-polynomial-path.md)

## Proof depends on

- [The contraction of a free contractible generator pair](../../cylinders-and-contractible-pairs/contractible-pair-contraction.md)
- [Tensoring a contracted rational complex](../../cylinders-and-contractible-pairs/tensor-factor-contraction.md)
- [Extending polynomial forms from the entire boundary](../simplex-forms/polynomial-boundary-extension.md), in dimension one.

## Sources

- Stephen Halperin, [*Lectures on minimal models*](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf#page=144), Mémoires de la SMF (N.S.) 9–10 (1983), (11.19)–(11.20), p. 141, for the maps and the endpoint acyclic-ideal argument in the nonnegative grading convention of Chapter 0, p. 9. Proposition 13.8 and its proof, pp. 174–175, give surjective restriction of scalar polynomial forms to the boundary, used here for the two endpoints.
- Domenico Fiorenza and Marco Manetti, [*$L_\infty$ structures on mapping cones*](https://doi.org/10.2140/ant.2007.1.301), Algebra & Number Theory 1 (2007), 301–330, §1, p. 303, for integer grading, and §3, p. 308, for the evaluation of $M[t,dt]$ as a surjective quasi-isomorphism, applied to $M=I$ with zero bracket and the unchanged scalar summand adjoined.
