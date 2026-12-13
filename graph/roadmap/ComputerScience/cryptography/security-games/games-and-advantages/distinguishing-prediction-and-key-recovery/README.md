# Distinguishing, prediction and key recovery

Which quantity is being measured? A test outputs a world bit and is judged by its acceptance gap. A message predictor receives an observation and is judged by its chance of guessing the hidden message or a specified function of it. A key-recovery strategy guesses the sampled key, while a forger must produce a valid tag for a fresh message. None of those success events is interchangeable.

- [Key Recovery Game](key-recovery-game-2.md)
- [Is Key Recovery Query Bounded](is-key-recovery-query-bounded.md)
- [Key-recovery experiment](key-recovery-game.md)
- [Blind-guess baseline](key-recovery-key-guessing.md)
- [Key recovery versus PRP security for the identity blockcipher](identity-cipher-key-recovery.md)

Related experiments: [conditional guessing probability](../../../randomness-extraction/conditional-guessing-probability-and-min-entropy.md) and [the fresh-message forgery experiment](../../../symmetric-key/pseudorandom-functions/mac-game.md).
