# Verified restart

Let the rounds be independent with common law $\mu$ (`Measure.infinitePi`), let `verify` be
sound (an accepted proposal is `correct`), let the per-round cost be measurable and at most $T + V$,
and let the acceptance set $A = \{w \mid \mathrm{verify}(\mathrm{propose}(w)) = \mathrm{true}\}$ be
measurable with $q \le \mu(A)$ for some $q > 0$. Then almost surely some round is accepted and the
proposal of the first accepted round is correct, `retryWork` is measurable, and its expectation is
at most $(T + V)/q$. The cost may depend on the proposal.
