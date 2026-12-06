# Linear sketch

A streaming algorithm over turnstile updates whose memory, apart from
its random seed, is `Ax` for a random matrix `A` with few rows `k` (H. Jowhari, M. Sağlam
and G. Tardos, PODS 2011, arXiv:1012.4889, Section 1): after reading an `M`-bounded stream
the memory is the encoding of `Ax`, and `decode` recovers `Ax` from the memory and the
seed, so the memory determines the sketch. Both laws are scoped to `M`-bounded streams,
where the sketch takes only finitely many values; they hold for arbitrary update lists
only when the codomain is finite. Deletions are handled, and sketches merge by addition
since `A` is linear. The variant reduced modulo a prime is the instance `S = ZMod p` for
a prime `p`.
