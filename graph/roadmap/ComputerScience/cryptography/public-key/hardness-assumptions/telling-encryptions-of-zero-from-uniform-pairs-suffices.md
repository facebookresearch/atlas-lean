# Telling encryptions of 0 from uniform pairs suffices

Consider [Regev's cryptosystem](regev-lwe-cryptosystem.md) with parameters $n$, $m$, $p$ and $\chi$, and an algorithm $W$ that takes a public key $((a_i, b_i))_{i=1}^m$ and a pair $(a, b) \in \mathbb{Z}_p^n \times \mathbb{Z}_p$ and accepts or rejects. Let $p_0(W)$ and $p_1(W)$ be the probabilities that $W$ accepts when $(a, b)$ encrypts $0$, respectively $1$, under the public key, and let $p_u(W)$ denote the acceptance probability of $W$ when $(a, b)$ is uniform on $\mathbb{Z}_p^n \times \mathbb{Z}_p$; in all three cases the keys are drawn as in the cryptosystem, and the probabilities are taken over the keys, the encryption or the uniform pair, and the coins of $W$. If $|p_0(W) - p_1(W)| \ge \delta$, then either $W$ itself or the algorithm $W'$ that runs $W$ on the public key and the pair $(a, b + \lfloor p/2 \rfloor)$ satisfies $|p_0 - p_u| \ge \delta/2$.

## Depends on

- [Regev's LWE public-key cryptosystem](regev-lwe-cryptosystem.md)

## Proof depends on

None.

## Sources

- O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*, Journal of the ACM 56(6) (2009), Article 34, doi:[10.1145/1568318.1568324](https://doi.org/10.1145/1568318.1568324) (not read; unverified); read in arXiv:2401.03703v1, whose numbering and pages are used: the proof of Lemma 5.4, p. 34, for the algorithm $W'$, whose shift by $\lfloor p/2 \rfloor$ is written $(p-1)/2$ there. <https://arxiv.org/abs/2401.03703v1>
