# Unclonable encryption, search and indistinguishability security

For an encryption
family indexed by the security parameter `n`, `gen n` samples a classical key and `enc n`
prepares a normalized quantum ciphertext for a classical `ℓ n`-bit message. The wanted pair
`notions` specifies the two security predicates: `notions.1` is search security and `notions.2`
is indistinguishability security. It does not assert that this encryption family is secure.

For every family of splitting channels and local measurements, search security bounds joint recovery
of an independently uniform message by `2 ^ (-ℓ n) + ε n`. For indistinguishability security, fix
two equal-length messages before sampling a fair bit `b` independently of the key. Encrypt the first
message if `b` is false and the second if it is true. Split that ciphertext, then reveal the key to
both parties. The probability that both output `b` is at most `1/2 + ε n`. In each notion `ε` is
nonnegative and has superpolynomial decay in the security parameter, and it may depend on the
attack.

The splitter receives neither the key nor the plaintext or challenge bit as an additional input.
Only the subsequent local measurements depend on the revealed key. Local ancillas and shared
randomness may be included in the splitter's output. All finite-dimensional channels and POVMs are
quantified over, without a computational restriction, as in the page's all-channel formulation.
Positive finite register dimensions are represented by `Fin (d + 1)`; message length and register
sizes may depend on `n`. Key generation need not be uniform. These are predicates on the encryption
interface; decryption correctness is a separate scheme condition.

## Sources

- Anne Broadbent and Sébastien Lord, "Uncloneable Quantum Encryption via Oracles", TQC 2020, LIPIcs 158, Article 4, https://doi.org/10.4230/LIPIcs.TQC.2020.4; ATLAS roadmap, "Unclonable encryption". The fixed-message-pair formulation with unrestricted finite channels and measurements is an adaptation, not the exact Broadbent–Lord experiment.
