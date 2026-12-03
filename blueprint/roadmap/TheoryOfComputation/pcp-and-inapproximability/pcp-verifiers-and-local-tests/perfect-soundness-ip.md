# Interactive proofs with positive completeness and perfect soundness

A decision
problem $L$ is in this class when there are polynomials $s$, $r$ and $q$ with
natural-number coefficients and polynomial-time functions $V_{\mathrm{msg}}$ (the
verifier's message function) and $V_{\mathrm{dec}}$ (its decision function) with the
following property. For a bitstring $x$, a prover $P$ (an arbitrary function from
transcripts to bitstrings) and a coin string $c$, let $G(P, c)$ be the outcome of the
shared interactive-proof game `IPGame` with message length cap $q(|x|)$, verifier
$V_{\mathrm{msg}}$ and $V_{\mathrm{dec}}$, prover $P$, input $x$, coins $c$, $r(|x|)$ rounds
and the empty initial transcript. Then for every bitstring $x$: if $L(x)$ is true, some
prover $P$ makes $G(P, c)$ true for at least one coin string $c \in \{0,1\}^{s(|x|)}$
(positive completeness); and if $L(x)$ is false, every prover $P$ makes $G(P, c)$ true
for no coin string $c \in \{0,1\}^{s(|x|)}$ (perfect soundness).

This is the positive-completeness / perfect-soundness variant of interactive proofs. It
differs from the bounded-error class `IP` of the shared file (completeness at least $2/3$,
soundness at most $1/3$), which equals `PSPACE` rather than sitting inside `NP`.
