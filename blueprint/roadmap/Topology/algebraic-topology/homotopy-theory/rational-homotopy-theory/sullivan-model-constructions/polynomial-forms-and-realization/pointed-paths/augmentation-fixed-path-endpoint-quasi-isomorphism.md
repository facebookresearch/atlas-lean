# Endpoint evaluation of an augmentation-fixed polynomial path

For an augmented commutative rational cochain algebra $(E,\epsilon)$, each endpoint $e_i:P_\epsilon(E)\to E$, $i\in\{0,1\}$, is a degreewise surjective quasi-isomorphism. Its kernel is the cochain complex $\ker\epsilon\otimes\ker(\operatorname{ev}_i:\Omega_1\to\mathbb Q)$. The pair $(e_0,e_1)$ is degreewise surjective onto $E\times_{\mathbb Q}E$, and constant inclusion gives a quasi-isomorphism $E\to P_\epsilon(E)$ factoring the diagonal of $E$ over $\mathbb Q$. The conclusion holds in every integer degree.

## Proof sketch

Constant paths split each endpoint; the augmentation-fixed decomposition identifies its kernel as stated. Put $s=t-i$. On the augmentation ideal of $\Omega_1$ at $i$, define $h(s^m)=0$ for $m\geq 1$ and $h(s^r\,ds)=s^{r+1}/(r+1)$ for $r\geq 0$. Then $dh+hd=1$ on the ideal, by differentiating the monomials. The signed tensor map $H(k\otimes\eta)=(-1)^{|k|}k\otimes h(\eta)$ contracts $\ker\epsilon\otimes\ker\operatorname{ev}_i$: the two terms differentiating $k$ cancel. The short exact sequence now gives the quasi-isomorphism at the endpoint, so the constant inclusion is a quasi-isomorphism as well. For a pair $(a,b)$ of homogeneous elements with $\epsilon(a)=\epsilon(b)$, the polynomial path $(1-t)a+tb$ has that constant augmentation and endpoints $a,b$. This gives surjectivity of the pair without asserting that it is a quasi-isomorphism.

## Depends on

- [The augmentation-fixed polynomial path algebra](augmentation-fixed-polynomial-path.md)

## Proof depends on

- [The contraction of a free contractible generator pair](../../cylinders-and-contractible-pairs/contractible-pair-contraction.md)
- [Tensoring a contracted rational complex](../../cylinders-and-contractible-pairs/tensor-factor-contraction.md)

## Sources

- Dennis Sullivan, [*Infinitesimal computations in topology*](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Publications Mathématiques de l’IHÉS 47 (1977), 269–331, §1, p. 277, and Proposition 2.3, pp. 282–283, for cochain contractions and their tensor signs; §3, pp. 283–285, for the polynomial path arguments. The formulas above specialize these contractions to the kernel of a fixed endpoint under augmentation.
