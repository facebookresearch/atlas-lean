# Replacing the public-key distribution in chosen-message security

Let two public-key distributions $\mathcal{P}_0, \mathcal{P}_1$ (for example honest keys and lossy or simulated keys) be used with the same encryption algorithm, and normalize the CPA advantage of an adversary as twice its absolute success bias, $2\,|\Pr[\text{win}] - 1/2|$. Then the CPA advantages of any adversary against keys from $\mathcal{P}_0$ and from $\mathcal{P}_1$ differ by at most twice the key-distinguishing advantage $k$ of a reduction that runs the adversary on the challenge key and encrypts the challenge itself: $|2a_0 - 2a_1| \le 2k$, where $a_0$ and $a_1$ are the two absolute success biases. Consequently, if $k$ is negligible in the security parameter, as it is when $\mathcal{P}_0$ and $\mathcal{P}_1$ are computationally indistinguishable to such reductions, so is the difference of the CPA advantages.

## Proof sketch

The reduction samples the challenge bit, runs the CPA experiment on the given public key, and outputs whether the adversary guessed correctly.

## Expansion

Statement prerequisites:

- [Public-key eavesdropping experiment](../../../security-games-and-reductions/generic-security-games/pub-cpa-game.md)

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023.
- J. Katz and Y. Lindell, "Introduction to Modern Cryptography", 3rd edition, CRC Press, 2020.
