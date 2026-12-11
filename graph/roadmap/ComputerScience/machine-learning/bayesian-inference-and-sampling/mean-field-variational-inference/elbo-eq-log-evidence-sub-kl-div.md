# ELBO via the canonical finite KL

Let $Z$ be a nonempty finite set with a
measurable space in which singletons are measurable, let $p : Z \to \mathbb{R}$ satisfy
$p(z) > 0$ for every $z \in Z$ (unnormalized; the scale need not be one), with evidence
$p(x) = \sum_z p(z)$, and let $Q$ be a probability mass function on $Z$ with
$Q(z) \ne 0$ for every $z$. Then the canonical posterior has masses $p(z)/p(x)$ and
$\mathrm{ELBO}(p, q) = \log p(x) - \mathrm{KL}(Q \parallel \mathrm{posterior}).\mathrm{toReal}$,
in nats, where $q(z)$ are the real masses of $Q$. This reuses
`elbo_eq_log_evidence_sub_kl` with the transport.
