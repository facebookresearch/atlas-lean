# Regev’s subset-sum encryption scheme

Let $n,m\ge 1$ be the dimension and number of samples, $q\ge 2$ an integer modulus, and $\chi$ a probability distribution on $\mathbb Z_q=\mathbb Z/q\mathbb Z$. Set $h=\lfloor q/2\rfloor$. All vector and scalar arithmetic below is modulo $q$.

**Key generation.** Choose a uniform secret column $s\in\mathbb Z_q^n$, a uniform matrix $A\in\mathbb Z_q^{m\times n}$, and a column $e\in\mathbb Z_q^m$ of independent samples from $\chi$, all independently. Keep $s$ secret and publish $(A,b)$, where $b=As+e$.

**Encryption.** To encrypt $\mu\in\{0,1\}$, choose a fresh uniform column $r\in\{0,1\}^m$, independently of the keys. The ciphertext is the pair

$$
(u,v)=(A^{\mathsf T}r,\ b^{\mathsf T}r+\mu h)\in\mathbb Z_q^n\times\mathbb Z_q.
$$

**Decryption.** Compute $z=v-u^{\mathsf T}s$. Output $0$ if $z$ is strictly closer to $0$ than to $h$ on the circle of residues, and $1$ otherwise, including in a tie. Here the distance from $x$ to $y$ is $\min(t,q-t)$ for the representative $0\le t<q$ of $x-y$.

## Depends on

- [Public-key encryption scheme](../../../security-games/generic-security-games/pkescheme.md)
- [Real LWE experiment: the law of the public samples](../lwe-real.md)
- [LWE error distribution](../lwe-errors.md)

## Proof depends on

None.

## Sources

- O. Regev, [“On lattices, learning with errors, random linear codes, and cryptography”](https://arxiv.org/abs/2401.03703v1), *Journal of the ACM* 56(6), Article 34 (2009), §5, “Private key” through “Decryption” (including the floor and the tie rule).
- C. Peikert, [“A decade of lattice cryptography”](https://doi.org/10.1561/0400000074), *Foundations and Trends in Theoretical Computer Science* 10(4) (2016), §5.2.1, “Description of the system”, equations (5.2.1)–(5.2.3) (public samples as columns rather than rows).
