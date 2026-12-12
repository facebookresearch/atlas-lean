# Password-authenticated key exchange in the standard model

Katz, Ostrovsky and Yung gave an efficient password-authenticated key-exchange protocol in the standard model, secure under DDH in the common reference string model with optimal resistance to dictionary attacks.

**Theorem (Katz–Ostrovsky–Yung, 2009).** Let $D$ be a dictionary of passwords from which each pair of parties shares a password chosen uniformly (more generally, from a distribution of min-entropy $\log_2 \lvert D \rvert$). Assuming the decisional Diffie–Hellman assumption holds, there is a three-round password-authenticated key-exchange protocol in the common reference string model such that for every probabilistic polynomial-time adversary that controls all communication and initiates at most $Q$ sessions in which it actively interferes with an honest party, the adversary's advantage in distinguishing a session key of an honest unexposed session from a random key is at most $Q/\lvert D \rvert + \mathrm{negl}(k)$, where $k$ is the security parameter, in the model of Bellare, Pointcheval and Rogaway.

## Expansion

The parties exchange Cramer–Shoup-style chosen-ciphertext-secure encryptions of the password under a public key in the common reference string, labelled with the transcript, and derive the session key from a smooth projective hash function evaluated on the other party's ciphertext. A party who encrypted the correct password can compute the hash using its witness, while for a ciphertext of a wrong password the hash value is statistically hidden; the only way to gain advantage is to submit a ciphertext of the correct password, which succeeds with probability $1/\lvert D \rvert$ per active session.

Key unstated prerequisites needed before this node is ready for formalization:

- Password-authenticated key exchange and its security model.
- Chosen-ciphertext-secure encryption with labels.
- Smooth projective hash functions over languages of encryptions.

## Depends on

- [Authenticated key exchange with static corruptions](authenticated-key-exchange-static-security.md)

## Proof depends on

- [Authenticated key exchange with static corruptions](authenticated-key-exchange-static-security.md)

## Sources

- J. Katz, R. Ostrovsky and M. Yung, "Efficient and secure authenticated key exchange using weak passwords", J. ACM 57(1) (2009), 1–39, [https://doi.org/10.1145/1613676.1613679](https://doi.org/10.1145/1613676.1613679) (main security theorem).
