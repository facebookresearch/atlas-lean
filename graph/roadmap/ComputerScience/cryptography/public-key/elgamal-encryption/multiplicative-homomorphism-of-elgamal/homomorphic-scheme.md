# ElGamal as a homomorphic encryption scheme

Let $G$ be a commutative group, $q \ge 1$ a
natural number and $g \in G$, and fix binary encodings of the elements of $G$, of $\mathbb{Z}/q$
and of $G \times G$. For $k \in G$ and $a \in \mathbb{Z}/q$ write $k^a$ for $k^{v(a)}$, where
$v(a) \in \{0, \dots, q - 1\}$ is the representative of $a$. This is the homomorphic encryption
scheme over the signature with one binary operation symbol, which acts on messages as the product
in $G$. Its messages and public keys are elements of $G$, both written with the encoding of $G$;
its secret keys are elements of $\mathbb{Z}/q$ and its ciphertexts are pairs in $G \times G$,
written with their encodings. Its key generation, encryption and decryption are those of ElGamal:
the secret key $x$ is uniform in $\mathbb{Z}/q$ and the public key is $g^x$; a message $m$ is
encrypted under a public key $u$ as $(g^\beta, u^\beta m)$ with $\beta$ uniform in $\mathbb{Z}/q$;
and a ciphertext $(c_1, c_2)$ decrypts with $x$ to $c_2 (c_1^x)^{-1}$, never rejecting. Its
evaluator, given a public key, a circuit and one ciphertext for each input wire, ignores the
public key, draws no coins and returns the value of the circuit on the ciphertexts, where the
symbol acts on $G \times G$ as the componentwise product.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023), Exercise 11.5 (p. 459), for the scheme, and its part (c), for the componentwise product of ciphertexts; C. Gentry, *A Fully Homomorphic Encryption Scheme*, Stanford University, 2009, §2.1 (p. 27), for the evaluation algorithm.
