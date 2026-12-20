# Symmetric encryption schemes with a security parameter

Let $\mathrm{String} = \{0, 1\}^*$ be the set of finite bit strings, $|x|$ the length of a string $x$, $\mathrm{Coins} = \{0, 1\}^\omega$ the set of infinite bit strings and $\mathrm{Parameter} = 1^*$ the set of security parameters, finite strings of ones; a parameter $\eta = 1^n$ is also read as the number $n$. Let $\mathrm{Plaintext}$, $\mathrm{Ciphertext}$ and $\mathrm{Key}$ be nonempty sets of finite strings, let $0$ be a fixed string in $\mathrm{Plaintext}$, and assume that $\mathrm{Plaintext}$ contains, together with any string $x$, every string of the same length as $x$. The set $\mathrm{Key}$ carries a fixed distribution, the uniform one when $\mathrm{Key}$ is finite.

An *encryption scheme* $\Pi = (\mathcal K, \mathcal E, \mathcal D)$ consists of three algorithms

$$\mathcal K : \mathrm{Parameter} \times \mathrm{Coins} \to \mathrm{Key}, \qquad \mathcal E : \mathrm{Key} \times \mathrm{String} \times \mathrm{Coins} \to \mathrm{Ciphertext}, \qquad \mathcal D : \mathrm{Key} \times \mathrm{String} \to \mathrm{Plaintext},$$

for key generation, encryption and decryption, each computable in time polynomial in the size of its input, the coins not counted. One writes $\mathcal E_k(x, r)$ for $\mathcal E(k, x, r)$ and $\mathcal D_k(y)$ for $\mathcal D(k, y)$; leaving out the coins, $\mathcal K(\eta)$ and $\mathcal E_k(x)$ denote the probability distributions over the coins and, used as sets, their supports. The scheme must satisfy, for every $\eta \in \mathrm{Parameter}$, every $k \in \mathcal K(\eta)$ and every $r \in \mathrm{Coins}$:

- $\mathcal D_k(\mathcal E_k(m, r)) = m$ for every $m \in \mathrm{Plaintext}$, and $\mathcal D_k(\mathcal E_k(m, r)) = 0$ for every string $m \notin \mathrm{Plaintext}$;
- the length $|\mathcal E_k(x, r)|$ depends only on $\eta$ and $|x|$.

Encryption is thus probabilistic and stateless.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The source notes that the encryption algorithm may treat a message outside $\mathrm{Plaintext}$ as the message $0$, and that one could also allow encryption to keep a state, which it does not do (Section 4.1, p. 12).

Other pages state related notions: a [private-key encryption scheme](../../security-games/generic-security-games/symm-enc-scheme.md) there has no security parameter and lets decryption return an error symbol.

## Sources

- M. Abadi and P. Rogaway, "Reconciling two views of cryptography (the computational soundness of formal encryption)", draft of the full paper dated 25 July 2000, <https://web.cs.ucdavis.edu/~rogaway/papers/equiv.pdf>: Section 4.1, pp. 11–12 (the elements of an encryption scheme).
- M. Abadi and P. Rogaway, "Reconciling two views of cryptography (the computational soundness of formal encryption)", *Journal of Cryptology* 15(2):103–127, 2002 (not read; unverified).
