# Commitment does not help in evidence games

In the setting of [Evidence game](evidence-game.md):

1. if some type $s$ has $s \in L(t)$ for every $t$, and $v(t) < v(T)$ for every $t \ne s$, then the vector with every entry equal to $v(T)$ is the unique optimal mechanism outcome;
2. the outcome of every equilibrium satisfying (A0) and (P0), and so every truth-leaning equilibrium outcome, is the unique optimal mechanism outcome;
3. there is a unique truth-leaning equilibrium outcome and a unique optimal mechanism outcome, and they coincide.

## Proof

*Existence of optimal mechanisms.* Moving each entry of an (IC) vector into $X = [x_0, x_1]$ preserves (IC) and, by part 2 of [Peaks of mixtures of single-peaked utilities lie between the peaks](peaks-of-mixtures-of-single-peaked-utilities-lie-between-the-peaks.md), raises $H$; so $H$ attains its maximum over (IC) vectors on the compact set of (IC) vectors in $X^T$.

*Part 1.* In-betweenness gives $v(R) \ge v(T)$ for every $R \ni s$. Let $\pi$ be an optimal (IC) vector, $\alpha = \min_t \pi_t$ and $R = \{r : \pi_r = \alpha\}$. Moving the common value of $\pi$ on $R$ slightly keeps (IC), so $\alpha$ maximizes $\sum_{t \in R} p_t h_t$, that is $\alpha = v(R)$; and $s \in R$ since $\pi_s \le \pi_t$ for all $t$, so $\alpha \ge v(T)$. For $t \ne s$, $\pi_t \ge \alpha \ge v(T) > v(t)$, where $h_t$ is decreasing, so $H(\pi) \le \sum_t p_t h_t(\alpha) = h_T(\alpha) \le h_T(v(T))$, with equality only if every $\pi_t = \alpha = v(T)$, by strict monotonicity past each peak. So the constant $v(T)$, which satisfies (IC), is the unique optimal vector.

*Part 2.* Let $(\sigma, \rho)$ be an equilibrium with (A0) and (P0) and outcome $\pi^\ast$, which satisfies (IC); by part 2 of [Truth-leaning equilibria exist](truth-leaning-equilibria-exist.md), every truth-leaning equilibrium outcome is of this form. For each used message $s$ let $T_s = \{t : \sigma(s \mid t) > 0\}$. For $t \ne s$ in $T_s$, [Truth-leaning equilibria reward each message at most its value](truth-leaning-equilibria-reward-each-message-at-most-its-value.md) gives $v(t) = \rho(t) < \pi^\ast_t = \pi^\ast_s = \rho(s) = v(q(s))$, so part 1 applies to the types $T_s$ with prior $q(s)$ and messages $L(t) \cap T_s$:

$$
\sum_{t \in T_s} q_t(s)h_t(\pi_t) \le \sum_{t \in T_s} q_t(s)h_t(\pi^\ast_t)
$$

for every (IC) $\pi$, with equality only if $\pi = \pi^\ast$ on $T_s$. Since $H(\pi) = \sum_s \bar\sigma(s)\sum_{t \in T_s} q_t(s)h_t(\pi_t)$ and the $T_s$ cover $T$, $H(\pi) \le H(\pi^\ast)$ with equality only if $\pi = \pi^\ast$.

*Part 3.* Truth-leaning equilibria exist, and by part 2 each of their outcomes equals the unique optimal mechanism outcome.

## Depends on

- [Evidence game](evidence-game.md)
- [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md)
- [Truth-leaning equilibrium of an evidence game](truth-leaning-equilibrium-of-an-evidence-game.md)
- [Condition (A0) in an evidence game](condition-a0-in-an-evidence-game.md)
- [Condition (P0) in an evidence game](condition-p0-in-an-evidence-game.md)
- [Optimal mechanism outcome of an evidence game](optimal-mechanism-outcome-of-an-evidence-game.md)

## Proof depends on

- [Outcomes of reward schemes in an evidence game](outcomes-of-reward-schemes-in-an-evidence-game.md)
- [Peaks of mixtures of single-peaked utilities lie between the peaks](peaks-of-mixtures-of-single-peaked-utilities-lie-between-the-peaks.md)
- [Truth-leaning equilibria exist](truth-leaning-equilibria-exist.md)
- [Truth-leaning equilibria reward each message at most its value](truth-leaning-equilibria-reward-each-message-at-most-its-value.md)

## Sources

- S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713: Section IV, Theorem 1, and Section V.B, Propositions 3 and 4, with proofs that this page follows; the existence of an optimal mechanism, which the source's proof of Proposition 3 uses, is shown here by restricting rewards to $X$.
