# Truth-leaning equilibria reward each message at most its value

In the setting of [Evidence game](evidence-game.md), let $(\sigma, \rho)$ be an equilibrium satisfying (A0) and (P0), with outcome $\pi$, and let $S = \{t : \bar\sigma(t) > 0\}$ be the set of messages used. Then:

1. $t \in S$ if and only if $\sigma(t \mid t) = 1$, if and only if $v(t) \ge \pi_t = \rho(t)$;
2. $t \notin S$ if and only if $\sigma(t \mid t) = 0$, if and only if $\pi_t > v(t) = \rho(t)$;
3. if $\sigma(s \mid t) > 0$ for some $s \ne t$, then $v(s) > v(t)$.

## Proof

If $t \in S$, some $t'$ has $\sigma(t \mid t') > 0$, so $t$ is a best reply for $t'$ and, as $t \in L(t) \subseteq L(t')$, for $t$; (A0) gives $\sigma(t \mid t) = 1$. Conversely $\sigma(t \mid t) > 0$ gives $t \in S$, which proves the first equivalences. If $t \notin S$, then $t$ is not a best reply for $t$ by (A0), so $\pi_t > \rho(t) = v(t)$ by (P0). If $t \in S$, put $\alpha = \pi_t = \rho(t)$; every $t' \ne t$ with $\sigma(t \mid t') > 0$ has $\sigma(t' \mid t') < 1$, so $t' \notin S$ and $v(t') < \pi_{t'} = \alpha$. If also $v(t) < \alpha$, then by [Peaks of mixtures of single-peaked utilities lie between the peaks](peaks-of-mixtures-of-single-peaked-utilities-lie-between-the-peaks.md) the posterior $q(t)$, supported on $t$ and such $t'$, would have $v(q(t)) < \alpha = \rho(t)$, contradicting (P); so $v(t) \ge \alpha$. The two cases give incompatible inequalities, which yields the second equivalences. For 3, $\sigma(s \mid t) > 0$ gives $s \in S$ and $t \notin S$, so $v(s) \ge \rho(s) = \pi_t > v(t)$.

## Depends on

- [Evidence game](evidence-game.md)
- [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md)
- [Condition (A0) in an evidence game](condition-a0-in-an-evidence-game.md)
- [Condition (P0) in an evidence game](condition-p0-in-an-evidence-game.md)

## Proof depends on

- [Peaks of mixtures of single-peaked utilities lie between the peaks](peaks-of-mixtures-of-single-peaked-utilities-lie-between-the-peaks.md)

## Sources

- S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713: Section V.A, Proposition 2 and Corollary 1, with proofs that this page follows.
