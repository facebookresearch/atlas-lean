# Multi-challenge left-or-right CPA experiment

**Multi-challenge left-or-right CPA experiment** (Boneh and Shoup, Attack Game 5.2,
Experiment `b`): a key `k ← Gen` and the adversary's coins are drawn, every query `(m₀, m₁)` of the
adversary is answered by a fresh encryption of `m_b` under `k`, that is of `m₀` for `b = false`
(Experiment `0`) and of `m₁` for `b = true` (Experiment `1`), and the experiment outputs the
adversary's bit.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023, Section 5.3, Attack Game 5.2.
