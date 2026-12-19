# Circular IND-CPA security for a key encoding

Let $(\mathrm{Gen},\mathrm{Enc},\mathrm{Dec})$ be a public-key encryption scheme with secret-key space $K$ and message space $M$. Fix a possibly randomized key encoding $\psi:K\to M^k$. The scheme is *$\psi$-circular IND-CPA secure* if the following modification is IND-CPA secure: generate $(sk,pk)\leftarrow\mathrm{Gen}(\kappa)$, encode $sk$, independently encrypt each of its $k$ encoded coordinates under $pk$, and append the resulting tuple $u=\mathrm{Enc}^*(pk,\psi(sk))$ to the public key. Encryption with $(pk,u)$ uses only $pk$; decryption is unchanged.

For the asymptotic security experiment, use the bit-output formulation described in footnote 9 of Definition 2. A stateful probabilistic polynomial-time adversary sees $(pk,u)$ **before** choosing two equal-length messages $m_0,m_1$. For a uniform secret bit $b$ it receives $\mathrm{Enc}(pk,m_b)$ and must output a bit $b'\in\{0,1\}$ on every run. If $p=\Pr[b'=b]$ and $q=\Pr[b'=1-b]$, then $p+q=1$; the paper's advantage for these adversaries is $(p-q)^2$. Security requires this advantage to be negligible in $\kappa$ for every such adversary. An always-abstaining algorithm is not a bit-output adversary. Definition 2 also allows abstention in its concrete measure; no zero-denominator convention is needed in the bit-output experiment. The challenge encrypts one of the adversary's messages, not a choice between the secret key and zero.

## Depends on

- [Public-key encryption scheme](../../../../security-games/generic-security-games/pkescheme.md)
- [Probabilistic polynomial-time Turing machines](../../../../security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md)
- [Negligible advantage](../../../../security-games/asymptotic-security/negligible-adv.md)

## Proof depends on

None.

## Sources

- Daniele Micciancio, [*Fully Composable Homomorphic Encryption*](https://cic.iacr.org/p/2/1/1/pdf), *IACR Communications in Cryptology* 2(1) (2025), §2, Definition 2 and footnote 9, p. 7; §2.1, Definition 3 and the preceding algorithms, pp. 7–8.
