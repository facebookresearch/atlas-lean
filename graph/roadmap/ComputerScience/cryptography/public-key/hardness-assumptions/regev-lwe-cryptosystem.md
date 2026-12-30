# Regev's LWE public-key cryptosystem

Let $n \ge 1$ and $m \ge 1$ be integers, let $p \ge 2$ be an integer, and let $\chi$ be a probability distribution on $\mathbb{Z}_p = \{0, 1, \dots, p - 1\}$ with addition modulo $p$. Regev's cryptosystem with these parameters is the following [public-key encryption scheme](../../security-games/generic-security-games/pkescheme.md) for single bits, with all arithmetic in $\mathbb{Z}_p$.

- Key generation: the private key is a uniformly random $s \in \mathbb{Z}_p^n$. The public key is $(a_i, b_i)_{i=1}^{m}$, where $a_1, \dots, a_m \in \mathbb{Z}_p^n$ are uniform and $e_1, \dots, e_m$ are drawn from $\chi$, all independently, and $b_i = \langle a_i, s \rangle + e_i$. In matrix form the public key is the matrix $A \in \mathbb{Z}_p^{m \times n}$ with rows $a_1, \dots, a_m$ together with the vector $b = As + e$, where $e = (e_1, \dots, e_m)$.
- Encryption: to encrypt a bit $\mu \in \{0, 1\}$, choose $S \subseteq \{1, \dots, m\}$ uniformly among all $2^m$ subsets, or equivalently its indicator vector $r \in \{0, 1\}^m$ uniformly, and output

    $$
    (u, v) = \Bigl(\sum_{i \in S} a_i,\ \mu \lfloor p/2 \rfloor + \sum_{i \in S} b_i\Bigr) = \bigl(r^{\mathsf T} A,\ r^{\mathsf T} b + \mu \lfloor p/2 \rfloor\bigr).
    $$

- Decryption: for $x \in \mathbb{Z}_p$ let $|x| = x$ if $x \in \{0, 1, \dots, \lfloor p/2 \rfloor\}$ and $|x| = p - x$ otherwise, the distance of $x$ from $0$. A ciphertext $(u, v)$ decrypts to $0$ if $x = v - \langle u, s \rangle$ is closer to $0$ than to $\lfloor p/2 \rfloor$, that is, if $|x| < |x - \lfloor p/2 \rfloor|$, and to $1$ otherwise.

## Depends on

- [Public-key encryption scheme](../../security-games/generic-security-games/pkescheme.md)

## Proof depends on

None.

## Sources

- O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*, Journal of the ACM 56(6) (2009), Article 34, doi:[10.1145/1568318.1568324](https://doi.org/10.1145/1568318.1568324) (not read; unverified); read in arXiv:2401.03703v1 (licensed CC BY 4.0, identical to the 2009 version apart from a fix in the proof of Claim 3.13), whose numbering and pages are used: §5, pp. 31–32, for the parameters, the keys, encryption and decryption, and p. 32 for the distance $|x|$ of an element of $\mathbb{Z}_p$ from $0$; §2, p. 12, for $\mathbb{Z}_p$. <https://arxiv.org/abs/2401.03703v1>
- C. Peikert, *A decade of lattice cryptography*, Foundations and Trends in Theoretical Computer Science 10(4) (2016), 283–424, doi:[10.1561/0400000074](https://doi.org/10.1561/0400000074) (not read; unverified); read in the author's copy dated February 17, 2016: §5.2.1, p. 35, for the public key as a matrix and encryption with a uniform binary vector. <https://web.eecs.umich.edu/~cpeikert/pubs/lattice-survey.pdf>
