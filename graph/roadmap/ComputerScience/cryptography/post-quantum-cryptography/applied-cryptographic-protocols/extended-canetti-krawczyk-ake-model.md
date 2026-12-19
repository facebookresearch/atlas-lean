# Extended Canetti–Krawczyk (eCK) security model for authenticated key exchange

The extended Canetti–Krawczyk (eCK) model formalizes authenticated key exchange security against active adversaries allowed to reveal any combination of long-term static keys and per-session ephemeral randomness short of a trivial compromise of both secret components of a test participant.

Consider a two-party authenticated key exchange (AKE) protocol in which each party $\hat{A}$ holds a long-term static key pair $(a, A)$ and each protocol session $\mathrm{sid}$ between initiator $\hat{A}$ and responder $\hat{B}$ generates fresh ephemeral randomness $(x, X)$ and $(y, Y)$ and derives a session key $K$.

Two completed sessions are **matching** if they have reversed initiator/responder identities and identical sent/received ephemeral messages. In the **extended Canetti–Krawczyk (eCK) security experiment**, an active PPT adversary $\mathcal{M}$ controls all network delivery and may adaptively issue:
- `Send`, `SessionKeyReveal`, `StaticKeyReveal` (corrupting a party's long-term key), and `EphemeralKeyReveal` (revealing the per-session ephemeral secret of a session) queries, plus a single `Test` query on a completed **fresh** session $\mathrm{sid}^*$ (receiving either the real session key or a uniform random key).

A completed session $\mathrm{sid}^*$ owned by $\hat{A}$ with peer $\hat{B}$ is **eCK-fresh** if $\mathcal{M}$ has not revealed the session key of $\mathrm{sid}^*$ or its matching session $\overline{\mathrm{sid}^*}$, and:
1. If a matching session $\overline{\mathrm{sid}^*}$ exists, $\mathcal{M}$ did not reveal *both* the static and ephemeral keys of $\hat{A}$ in $\mathrm{sid}^*$, nor *both* the static and ephemeral keys of $\hat{B}$ in $\overline{\mathrm{sid}^*}$.
2. If no matching session exists, $\mathcal{M}$ did not reveal both the static and ephemeral keys of $\hat{A}$ in $\mathrm{sid}^*$, nor the static key of $\hat{B}$.

An AKE protocol is **eCK-secure** if $\mathcal{M}$ has negligible advantage in guessing the `Test` bit, simultaneously capturing weak perfect forward secrecy, key-compromise impersonation (KCI) resistance, and maximum exposure to ephemeral-key leakage.

## Depends on

- [Authenticated key exchange with static corruptions](../../public-key/diffie-hellman-key-exchange/anonymous-and-authenticated-key-exchange/authenticated-key-exchange-static-security.md)

## Proof depends on

None.

## Sources

- B. LaMacchia, K. Lauter, and A. Mityagin, "Stronger security of authenticated key exchange", in *ProvSec 2007*, Lecture Notes in Computer Science 4784, Springer, 2007, pp. 1–16, [doi:10.1007/978-3-540-75670-5_1](https://doi.org/10.1007/978-3-540-75670-5_1), Section 2 (Definitions 1 and 2).
- R. Canetti and H. Krawczyk, "Analysis of key-exchange protocols and their use for building secure channels", in *EUROCRYPT 2001*, Lecture Notes in Computer Science 2045, Springer, 2001, pp. 453–474, [doi:10.1007/3-540-44987-6_28](https://doi.org/10.1007/3-540-44987-6_28).
