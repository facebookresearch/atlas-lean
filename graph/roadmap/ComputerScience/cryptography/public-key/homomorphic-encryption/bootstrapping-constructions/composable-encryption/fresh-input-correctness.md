# Homomorphic correctness on fresh encryptions

Fix a public-key encryption scheme with evaluator $\mathrm{Eval}$, message space $M$ and function family $F$. For a tuple $m=(m_1,\ldots,m_w)$ write $\mathrm{Enc}^*(pk,m)$ for the tuple obtained by independently encrypting its coordinates under $pk$. The scheme is *$F$-homomorphic* if, for every $f:M^w\to M$ in $F$ and every $m\in M^w$,

$$
\mathrm{Dec}\bigl(sk,\mathrm{Eval}(pk,f,\mathrm{Enc}^*(pk,m))\bigr)=f(m)
$$

with overwhelming probability over the key pair $(sk,pk)\leftarrow\mathrm{Gen}(\kappa)$ and the coins of encryption and evaluation. Here $\kappa$ is the security parameter: the failure probability is less than $\kappa^{-a}$ for every constant $a>0$ and all sufficiently large $\kappa$. Perfect correctness requires the equality with probability one. The inputs to evaluation in this definition are fresh encryptions of the specified messages.

## Depends on

- [Public evaluation on ciphertexts](public-evaluation.md)
- [Negligible advantage](../../../../security-games/asymptotic-security/negligible-adv.md)

## Proof depends on

None.

## Sources

- Daniele Micciancio, [*Fully Composable Homomorphic Encryption*](https://cic.iacr.org/p/2/1/1/pdf), *IACR Communications in Cryptology* 2(1) (2025), §2, p. 6 (probability conventions and componentwise encryption); §2.2, Definition 5 and equation (2), pp. 8–9.
