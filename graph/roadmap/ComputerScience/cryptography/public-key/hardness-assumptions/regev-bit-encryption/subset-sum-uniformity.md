# Uniformity of binary subset sums with an entropy margin

For security parameter $n$, let $q=q(n)\ge 2$ be an integer modulus and $m=m(n)$ a positive, polynomially bounded integer. Independently sample a uniform matrix $C\in\mathbb Z_q^{m\times(n+1)}$, a uniform binary column $r\in\{0,1\}^m$, and a uniform column $U\in\mathbb Z_q^{n+1}$. If

$$
m-(n+1)\log_2 q=\omega(\log n),
$$

then the joint laws of $(C,C^{\mathsf T}r)$ and $(C,U)$ have negligible total variation distance as $n\to\infty$. In particular the matrix is revealed in both laws. The hypothesis means that the excess number of random bits divided by $\log_2 n$ tends to infinity; negligible distance means smaller than $n^{-c}$ eventually for every constant $c>0$.

## Proof sketch

Regev applies the collision calculation for two different binary selectors to a uniform tuple of group elements. For a fixed tuple $g$, let $P_g$ be the law of its random subset sum and $U_G$ the uniform law on the group $G$. Claim 5.3 bounds the expectation over $g$ of the **unhalved** distance $\sum_{a\in G}|P_g(a)-U_G(a)|$ by $\sqrt{|G|/2^m}$. Here the group is $\mathbb Z_q^{n+1}$. Goldwasser, Kalai, Peikert and Vaikuntanathan give the matrix form of the leftover hash argument: once binary-input min-entropy exceeds the output length by $\omega(\log n)$, the matrix and its product are jointly statistically close to uniform.

## Depends on

- [Total variation distance between finite measures](../../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)
- [Negligible advantage](../../../security-games/asymptotic-security/negligible-adv.md)

## Proof depends on

- [Collision probability of binary subset-sum hashing](subset-sum-collisions.md)
- [Leftover hash lemma](../../../randomness-extraction/leftover-hash-lemma.md)

## Sources

- O. Regev, [“On lattices, learning with errors, random linear codes, and cryptography”](https://arxiv.org/abs/2401.03703v1), *Journal of the ACM* 56(6), Article 34 (2009), §2 (distance convention), §5, Claim 5.3 and its application in Lemma 5.4.
- S. Goldwasser, Y. Kalai, C. Peikert and V. Vaikuntanathan, [“Robustness of the learning with errors assumption”](https://web.eecs.umich.edu/~cpeikert/pubs/robustlwe.pdf), *Innovations in Computer Science* (2010), 230–240, §2.2, Lemma 1, and §3.1, proof of Theorem 4 (the binary-input min-entropy condition for $(C,Cs)$). Here the binary input is uniform on $m$ bits and the output has $n+1$ residues.
