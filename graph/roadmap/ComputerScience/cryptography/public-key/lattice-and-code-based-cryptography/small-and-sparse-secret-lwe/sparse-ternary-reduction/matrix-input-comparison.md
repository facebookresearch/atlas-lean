# The matrix-input comparison in sparse-secret LWE

Consider integers $q\ge1$, $m,\ell\ge1$, $1<k<n$ and width $\sigma>0$. For $d,N,w$ write $B(d,N,w)=SA+E\bmod q$, where $A\in\mathbb Z_q^{d\times N}$ and $S\in\mathbb Z_q^{m\times d}$ are independent uniform matrices and the independent error matrix has independent $D_{\mathbb Z,w}$ entries. Only the labels $B$, not $A$, are fed to the randomized sparse-secret map $\varphi$.

The comparison to be accounted for in Lemma 14 is between the law of $\varphi(B(\ell,n-1,\sigma))$ and that of $B(\ell+1,n+1,2\sigma)$. Expand the last extraction step for the specified modulus and the fixed-weight secret: for independent uniform $A'\in\mathbb Z_q^{(\ell+1)\times n}$ and uniform $z\in\{-1,0,1\}^n$ of weight $k$, compare $(A',A'z\bmod q)$ with $(A',b)$ for an independent uniform $b\in\mathbb Z_q^{\ell+1}$. Track the entropy hypothesis $k\log_2(n/k)\ge(\ell+1)\log_2 q+\omega(\log\lambda)$, the primitive-vector error $\log(q)/2^\ell$, and the Gaussian error at $\sigma\ge4\sqrt{\omega(\log\lambda)+\ln n+\ln m}$ separately, with $\lambda$ the security parameter.

## Depends on

- [The randomized matrix map for sparse-secret LWE](sparse-randomized-map.md)
- [Decision LWE with a shared public matrix and a matrix secret](matrix-secret-lwe.md)
- [Total variation distance between finite measures](../../../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)
- [Guessing probability, min-entropy and collision probability](../../../../randomness-extraction/guessing-probability-min-entropy-and-collision.md)
- [Negligible advantage](../../../../security-games/asymptotic-security/negligible-adv.md)

## Proof depends on

- [Min-entropy of a fixed-weight ternary secret](sparse-secret-entropy.md)
- [Leftover hash lemma](../../../../randomness-extraction/leftover-hash-lemma.md)
- [Probability of a nonprimitive uniform vector modulo an integer](primitive-column.md)
- [A Gaussian-preserving gadget for fixed-weight ternary secrets](sparse-gadget.md)
- [A signed involution taking a sparse secret to its standard support](signed-permutation.md)

## Sources

- A. Gupte, N. Vafa and V. Vaikuntanathan, “Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures,” [FOCS 2022](https://doi.org/10.1109/FOCS54457.2022.00112); numbering from the [full version, arXiv:2204.02550v3](https://arxiv.org/abs/2204.02550v3), §3, Lemmas 1 and 7; §4, Lemma 14, final paragraph of the proof.
