# Circular (key-dependent message) security

For each security parameter $n\in\mathbb N$, take a [public-key encryption scheme](../../../security-games/generic-security-games/pkescheme.md) with message space $\{0,1\}^{\ell(n)}$ and an injective secret-key encoding $\operatorname{enc}_n$ into it. An adversary at parameter $n$ has a nonempty coin space with a specified probability law; it uses these coins to return a bit from a public key and a ciphertext. Fix a nonempty class of admissible adversary families. The class is a parameter: a computational interpretation supplies the intended efficient families, including their coin laws.

The basic *(single-key) circular security* condition requires negligible [advantage](../../../security-games/games-and-advantages/advantage.md) for each admissible family in distinguishing $(pk,E(pk,\operatorname{enc}_n(sk)))$ from $(pk,E(pk,0^{\ell(n)}))$. Each experiment draws one paired $(pk,sk)$ by key generation, uses the scheme's randomized encryption, and samples the adversary's coins independently. The advantage is the absolute difference in the two probabilities of returning $1$. For each family this real-valued function of $n$ must be bounded above by a rational-valued negligible function.

One may additionally supply a nonempty class of adversary families for the [public-key eavesdropping experiment](../../../security-games/generic-security-games/pub-cpa-game.md). In that case also require negligible [guessing advantage](../../../security-games/games-and-advantages/guess-advantage.md) $\lvert\Pr[\mathrm{win}]-1/2\rvert$ for every family in that class when it receives $pk$ and one randomized encryption of $\operatorname{enc}_n(sk)$ before choosing its two messages. The fair challenge bit selects one of those messages to encrypt under the same $pk$ using the original encryption algorithm. With no such class, only the basic distinguishing condition is imposed.

## Sources

- D. Boneh, S. Halevi, M. Hamburg and R. Ostrovsky, "Circular-Secure Encryption from Decision Diffie-Hellman", Advances in Cryptology (CRYPTO 2008), LNCS 5157, 2008.
- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023.
