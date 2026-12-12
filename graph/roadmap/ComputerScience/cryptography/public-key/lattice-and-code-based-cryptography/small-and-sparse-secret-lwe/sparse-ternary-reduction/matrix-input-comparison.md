# The matrix-input comparison in sparse-secret LWE

Fix positive integers $q,m,n,\ell,k$ with $1<k<n$, a security parameter $\lambda$, and $\sigma,\epsilon>0$. For positive integers $d,N$ and width $w>0$, let $B(d,N,w)=SA+E\bmod q$, where $A\in\mathbb Z_q^{d\times N}$ and $S\in\mathbb Z_q^{m\times d}$ are independent and uniform, and $E$ has independent $D_{\mathbb Z,w}$ entries independent of $A,S$. The full LWE sample reveals $(A,B)$; the randomized sparse-secret map $\varphi$ takes only the labels $B$.

Lemma 14 refers to the hypotheses of Theorem 5. Its numerical hypotheses are

$$
\frac{\log(q)}{2^\ell}=\operatorname{negl}(\lambda),\qquad
\sigma\ge4\sqrt{\omega(\log\lambda)+\ln n+\ln m},\qquad
k\log_2(n/k)\ge(\ell+1)\log_2q+\omega(\log\lambda).
$$

Theorem 5 also assumes that for each of $(d,N,w)=(\ell,n-1,\sigma)$ and $(\ell+1,n+1,2\sigma)$, no distinguisher running in time $T+\operatorname{poly}(n,m,\log q,\log\lambda)$ distinguishes the full sample from uniform on $\mathbb Z_q^{d\times N}\times\mathbb Z_q^{m\times N}$ with advantage $\epsilon-\operatorname{negl}(\lambda)$.

The proof obligation for Lemma 14 is **statistical**: establish that the total variation distance between the following two laws is negligible in $\lambda$:

$$
d_{\mathrm{TV}}\!\left(\mathcal L\bigl(\varphi(B(\ell,n-1,\sigma))\bigr),\,
\mathcal L\bigl(B(\ell+1,n+1,2\sigma)\bigr)\right)\le\operatorname{negl}(\lambda).
$$

Here $\mathcal L$ denotes the law of a random matrix; a negligible function eventually falls below every inverse polynomial in $\lambda$. Expand the final extraction step for the stated modulus and a fixed-weight secret: compare $(A',A'z\bmod q)$ with $(A',b)$, where $A'\in\mathbb Z_q^{(\ell+1)\times n}$ and $b\in\mathbb Z_q^{\ell+1}$ are uniform, $z$ is uniform over ternary vectors of weight $k$ in $\{-1,0,1\}^n$, and all three are independent. Track the extraction, primitive-vector and Gaussian errors separately.

## Depends on

- [The randomized matrix map for sparse-secret LWE](sparse-randomized-map.md)
- [Decision LWE with a shared public matrix and a matrix secret](matrix-secret-lwe.md)
- [Distinguishing advantage](../../../../security-games/games-and-advantages/advantage.md)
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

- A. Gupte, N. Vafa and V. Vaikuntanathan, “Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures,” [FOCS 2022](https://doi.org/10.1109/FOCS54457.2022.00112); numbering from the [full version, arXiv:2204.02550v3](https://arxiv.org/abs/2204.02550v3), §3, Lemmas 1 and 7; §4, Theorem 5 and Lemma 14, including the final paragraph of its proof.
