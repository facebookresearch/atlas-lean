# Truth-leaning equilibria exist

In the setting of [Evidence game](evidence-game.md):

1. truth-leaning equilibria exist;
2. for every truth-leaning equilibrium $(\sigma, \rho)$ there is an equilibrium $(\sigma', \rho)$ that satisfies (A0) and (P0) and has the same outcome.

## Proof

*Existence in $\Gamma^\varepsilon$.* The constrained strategies form a nonempty compact convex set $\Sigma^\varepsilon$ in $\mathbb{R}^{T \times T}$. For $\sigma \in \Sigma^\varepsilon$ every message $s$ has $\bar\sigma(s) \ge \varepsilon_{s|s}p_s > 0$, so $q(s)$ depends continuously on $\sigma$, and so does $\rho^\sigma(s) = v(q(s))$ by part 3 of [Peaks of mixtures of single-peaked utilities lie between the peaks](peaks-of-mixtures-of-single-peaked-utilities-lie-between-the-peaks.md). The agent's best replies to $\rho^\sigma$ maximize, type by type, a function linear in $\sigma'$ and continuous in $(\sigma, \sigma')$ over a fixed polytope, so they form a nonempty convex set and a limit of best replies is a best reply. By the [Kakutani fixed-point theorem](../../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md) the best-reply correspondence has a fixed point, an equilibrium of $\Gamma^\varepsilon$.

*Limits.* Rewards $v(q)$ lie in the compact interval $X$, so equilibria $(\sigma^n, \rho^n)$ of $\Gamma^{\varepsilon^n}$ with $\varepsilon^n \to 0$ have a convergent subsequence, with limit $(\sigma, \rho)$. If $\sigma(s \mid t) > 0$, then for large $n$, $\sigma^n(s \mid t)$ exceeds the forced minimum, so $s$ is a best reply in $\Gamma^{\varepsilon^n}$, and letting $n \to \infty$ gives (A); if $\bar\sigma(s) > 0$, then $q^n(s) \to q(s)$ and $\rho(s) = v(q(s))$ by continuity, which is (P).

*Part 2.* Let $(\sigma, \rho)$ be the limit of equilibria $(\sigma^n, \rho^n)$ of $\Gamma^{\varepsilon^n}$ and suppose $\sigma(t \mid t) < 1$. Then some $s \ne t$ in $L(t)$ has $\sigma^n(s \mid t) > 0$ for large $n$, so $\rho^n(s) \ge \rho^n(t) + \varepsilon^n_t > \rho^n(t)$; any type $r \ne t$ with $t \in L(r)$ also has $s \in L(r)$ by (L2), so $t$ is not a best reply for $r$ and $\sigma^n(t \mid r) = 0$. Hence $q^n(t) = \mathbf 1_t$ and $\rho^n(t) = v(t)$, and in the limit: if $\sigma(t \mid t) < 1$ then $\sigma(t \mid r) = 0$ for all $r \ne t$ and $\rho(t) = v(t)$. This gives (P0). If moreover $t$ is a best reply for $t$, every message $s \ne t$ used by $t$ has $v(q(s)) = \rho(s) = \rho(t) = v(t)$; let type $t$ send only $t$. The new posterior $q'(s)$ satisfies $q(s) = \lambda q'(s) + (1 - \lambda)\mathbf 1_t$ for some $\lambda \in (0, 1]$, and $h_{q(s)}'$ and $h_t'$ vanish at $v(t)$, so $h_{q'(s)}'$ vanishes there and $v(q'(s)) = v(t)$. The modified pair is an equilibrium with the same rewards and outcome, still satisfying (P0); repeating for each such $t$ gives (A0).

## Depends on

- [Evidence game](evidence-game.md)
- [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md)
- [Truth-leaning equilibrium of an evidence game](truth-leaning-equilibrium-of-an-evidence-game.md)
- [Condition (A0) in an evidence game](condition-a0-in-an-evidence-game.md)
- [Condition (P0) in an evidence game](condition-p0-in-an-evidence-game.md)

## Proof depends on

- [Peaks of mixtures of single-peaked utilities lie between the peaks](peaks-of-mixtures-of-single-peaked-utilities-lie-between-the-peaks.md)
- [Kakutani fixed-point theorem](../../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)

## Sources

- S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713: Section III.D, Proposition 1, with the proof in Appendix A, which this page follows.
