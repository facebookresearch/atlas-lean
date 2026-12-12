# Nonce-respecting forger

**Nonce-respecting forger** (Boneh and Shoup, Attack Game 7.4, which requires `Nᵢ ≠ Nⱼ` for
all `j < i`). A forger against a MAC on message–nonce pairs is nonce-respecting when, for all of
its coins and every deterministic tagging oracle `O`, the nonces of its queries, in order, are
distinct. This restricts forgers; no oracle rejects a query. It quantifies over every tagging
oracle rather than over the runs of one scheme, because the proof of Theorem 7.10 runs the same
forger against a truly random function.
