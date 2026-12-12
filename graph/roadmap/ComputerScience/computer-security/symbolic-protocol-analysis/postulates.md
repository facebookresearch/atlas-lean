# Postulates

A set `d` of BAN formulas is closed under the BAN postulates when it is closed under
`Formula.SynEquiv` and under the following rules, where `privateKeyOf k` is the private key
matching the public key `k` and an originator is the principal recorded in a ciphertext.

* Message meaning: if `p` believes that `k` is a good key shared with `q` and sees `x` encrypted
  under `k`, or believes that `k` is `q`'s public key and sees `x` encrypted under
  `privateKeyOf k`, in both cases by an originator other than `p`, or believes that `y` is a
  secret shared with `q` and sees `x` combined with `y`, then `p` believes that `q` once said
  `x`.
* Nonce verification: if `p` believes that `x` is fresh and that `q` once said `x`, and `x` is
  cleartext, then `p` believes that `q` believes `x`.
* Jurisdiction: if `p` believes that `q` controls `x` and that `q` believes `x`, then `p`
  believes `x`.
* Observation: `p` sees both conjuncts of a conjunction it sees and the payload `x` of a secret
  combination of `x` with `y` it sees. It sees `x` when it sees `x` encrypted, by an originator
  other than `p`, under a key it believes is a good key shared between it and some principal,
  under `k` when it believes `k` is its own public key, or under `privateKeyOf k` when it
  believes `k` is someone's public key.
* Freshness: if `p` believes that `x` is fresh, it believes that both conjunctions of `x` with
  any `y` are fresh, that `x` encrypted under any key by any originator is fresh, and that both
  secret combinations of `x` with any `y`, with `x` as the payload and as the secret, are fresh.
* Belief conjunction: if `p` believes `x` and believes `y`, it believes their conjunction; if
  `p` believes a conjunction, or believes that `q` believes or once said a conjunction, then the
  same holds for each conjunct.
