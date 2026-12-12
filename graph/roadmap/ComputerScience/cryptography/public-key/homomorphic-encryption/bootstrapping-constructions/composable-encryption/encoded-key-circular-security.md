# Circular IND-CPA security for a key encoding

Let $(\mathrm{Gen},\mathrm{Enc},\mathrm{Dec})$ be a public-key encryption scheme with secret-key space $K$ and message space $M$. Fix a possibly randomized key encoding $\psi:K\to M^k$. The scheme is *$\psi$-circular IND-CPA secure* if the following modification is IND-CPA secure: generate $(sk,pk)\leftarrow\mathrm{Gen}(\kappa)$, encode $sk$, independently encrypt each of its $k$ encoded coordinates under $pk$, and append the resulting tuple $u=\mathrm{Enc}^*(pk,\psi(sk))$ to the public key. Encryption with $(pk,u)$ uses only $pk$; decryption is unchanged.

In the game, a stateful probabilistic polynomial-time adversary sees $(pk,u)$ **before** choosing two equal-length messages $m_0,m_1$. A uniform secret bit $b$ selects its challenge $\mathrm{Enc}(pk,m_b)$. The adversary answers with a bit or abstains. Write $p$ for the probability of a correct bit and $q$ for that of an incorrect bit; abstentions contribute to neither. For $p+q>0$ the advantage in Definition 2 is $(p-q)^2/(p+q)$. Security requires negligible advantage in the security parameter $\kappa$ for every such adversary. The challenge encrypts one of the adversary's messages, not a choice between the secret key and zero.

## Depends on

- [Public-key encryption scheme](../../../../security-games/generic-security-games/pkescheme.md)
- [Probabilistic polynomial-time Turing machines](../../../../security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md)
- [Negligible advantage](../../../../security-games/asymptotic-security/negligible-adv.md)

## Proof depends on

None.

## Sources

- Daniele Micciancio, [*Fully Composable Homomorphic Encryption*](https://cic.iacr.org/p/2/1/1/pdf), *IACR Communications in Cryptology* 2(1) (2025), §2, Definition 2 and footnote 9, p. 7; §2.1, Definition 3 and the preceding algorithms, pp. 7–8.
