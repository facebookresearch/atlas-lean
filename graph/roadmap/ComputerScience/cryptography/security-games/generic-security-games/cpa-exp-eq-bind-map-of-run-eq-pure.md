# CPA experiment with pure stages

If for every coin value `r` the first stage returns the
pair `m r` and the continuation `c ↦ OracleComp.done (guess r c)` without querying the oracle,
`cpaExp` samples `r`, encrypts the selected message under a fresh key, and applies `guess r` to the
ciphertext. Key generation, encryption, and the adversary's coins are modeled by arbitrary,
possibly nonuniform, probability mass functions. The carrier types need not be finite.
