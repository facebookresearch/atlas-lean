# Waters adaptively secure IBE in the standard model

Waters gave an identity-based encryption scheme that is fully (adaptively) secure in the standard model under the decisional bilinear Diffie–Hellman assumption, with a polynomial reduction loss, and derived a signature scheme from it.

**Theorem (Waters, 2005).** Let $G, G_T$ be groups of prime order $p$ with generator $g$ and non-degenerate bilinear map $e : G \times G \to G_T$, let identities be strings $v \in \{0,1\}^n$, and let $q \ge 1$ be an upper bound on the number of private-key queries the adversary is allowed (an adversary may make fewer queries, including none). Public parameters are $g, g_1 = g^\alpha, g_2, u', u_1, \dots, u_n$ with all group elements uniform, and the master key is $g_2^\alpha$; for $v \in \{0,1\}^n$ put $V(v) = u' \prod_{i : v_i = 1} u_i$. The key for $v$ is $(g_2^\alpha V(v)^r, g^r)$ for uniform $r \in \mathbb{Z}_p$, and $M \in G_T$ is encrypted as $(e(g_1, g_2)^t M, g^t, V(v)^t)$ for uniform $t$. In the IND-ID-CPA game the challenge identity must differ from every identity whose key was requested, before or after the challenge. Assume $p > 4 q (n+1)$ and put $\lambda = 1/(8(n+1)q)$. If an adversary running in time $t$ and making at most $q$ key queries has advantage $\varepsilon > 0$ in the IND-ID-CPA game, then there is an algorithm that distinguishes decisional BDH tuples with advantage at least

$$
\frac{\varepsilon}{32 (n+1) q} \quad \text{in time} \quad t + O\big(\varepsilon^{-2} \ln(\varepsilon^{-1})\, \lambda^{-1} \ln(\lambda^{-1})\big).
$$

Consequently, if no algorithm running in time $t_0 \ge t + O(\varepsilon^{-2} \ln(\varepsilon^{-1}) \lambda^{-1} \ln(\lambda^{-1}))$ distinguishes decisional BDH with advantage $\varepsilon'$ or more, then every such adversary has $\varepsilon < 32(n+1)q\,\varepsilon'$.

## Expansion

The simulator sets $m = 4q$, chooses $k \in \{0, \dots, n\}$ uniformly and secret integers $x', x_1, \dots, x_n \in \{0, \dots, m-1\}$, and programs $u' = g_2^{p - k m + x'} g^{y'}$ and $u_i = g_2^{x_i} g^{y_i}$, so that $V(v) = g_2^{F(v)} g^{J(v)}$ with $F(v) = p - k m + x' + \sum_{i: v_i = 1} x_i$. The condition $p > m(n+1)$ ensures that $F(v) \equiv 0 \pmod p$ exactly when the integer $x' + \sum_{v_i = 1} x_i$ equals $k m$. Keys can be simulated for identities with $F(v) \not\equiv 0$, and the challenge can embed the BDH instance when $F(v^*) \equiv 0$. The probability that all queried identities are simulatable and the challenge is embeddable is about $1/(8 (n+1) q)$, but it depends on the adversary's queries; the artificial-abort step estimates it by sampling and aborts to equalize it, which costs the factor $4$ and the additive running-time term.

The paper also derives a signature scheme from the IBE (a signature on $v$ is a private key for identity $v$) and states its unforgeability under the computational Diffie–Hellman assumption with the proof omitted; that clause is not part of this statement.

Key unstated prerequisites needed before this node is ready for formalization:

- Adaptive (full) IND-ID-CPA security for identity-based encryption with a bound on key queries.
- The integer partitioning of identities modulo $p$ and the requirement $p > 4q(n+1)$.
- The artificial-abort technique and its sampling cost.

## Depends on

- [Identity-based encryption and its security notions](../../chosen-ciphertext-security/public-key-encryption-notions-and-relations/identity-based-encryption.md)
- [Pairing-based assumptions: BDH and t-SDH](../pairing-based-assumptions-bdh-and-t-sdh.md)

## Proof depends on

- [Pairing-based assumptions: BDH and t-SDH](../pairing-based-assumptions-bdh-and-t-sdh.md)

## Sources

- B. Waters, "Efficient Identity-Based Encryption Without Random Oracles", Advances in Cryptology – EUROCRYPT 2005, LNCS 3494, 114–127, [https://doi.org/10.1007/11426639_7](https://doi.org/10.1007/11426639_7) (§5, Theorem 1: the reduction with advantage $\varepsilon/[32(n+1)q]$, $\lambda = 1/[8(n+1)q]$ and the artificial-abort sampling overhead).
