# Examples of evidence games

The following examples use the setting of [Evidence game](evidence-game.md) with quadratic loss $h_t(x) = -(x - v(t))^2$, so that $v(q) = \sum_t q_t v(t)$.

1. *Salary negotiation.* Types $t_-, t_0, t_+$ have values $30, 60, 90$ and probabilities $\tfrac14, \tfrac12, \tfrac14$, with $L(t_0) = \{t_0\}$, $L(t_-) = \{t_-, t_0\}$ and $L(t_+) = \{t_+, t_0\}$. The unique optimal mechanism outcome, which is also the unique truth-leaning equilibrium outcome, gives $90$ to $t_+$ and $50$ to $t_-$ and $t_0$.
2. *Salary negotiation with two pieces of evidence.* Types $t_-, t_0, t_\pm, t_+$ have values $30, 60, 42, 102$ and probabilities $\tfrac14, \tfrac12, \tfrac1{20}, \tfrac15$, with $L(t_0) = \{t_0\}$, $L(t_-) = \{t_-, t_0\}$, $L(t_+) = \{t_+, t_0\}$ and $L(t_\pm) = T$. The unique optimal mechanism outcome, which is also the unique truth-leaning equilibrium outcome, gives $90$ to $t_+$ and $t_\pm$ and $50$ to $t_-$ and $t_0$; and the profile in which every type sends $t_0$, with $\rho(t_0) = 60$ and $\rho(s) \le 60$ for $s \ne t_0$, is an equilibrium that is not truth-leaning.
3. *A mixed truth-leaning equilibrium.* $T = \{0, 2, 3\}$ with $v(t) = t$, uniform prior, $L(0) = T$, $L(2) = \{2\}$, $L(3) = \{3\}$: the unique truth-leaning equilibrium has type $0$ send $2$ with probability $\tfrac15$ and $3$ with probability $\tfrac45$, and its outcome gives every type $\tfrac53$.
4. *Several truth-leaning equilibria.* $T = \{0, 1, 3, 4\}$ with $v(t) = t$, uniform prior, $L(0) = T$, $L(1) = \{1, 3, 4\}$, $L(3) = \{3, 4\}$, $L(4) = \{4\}$: the unique optimal mechanism outcome gives every type $2$, and for every $\alpha \in [0, \tfrac13]$ the pair with $\rho = (0, 1, 2, 2)$, $\sigma(\cdot \mid 0) = (0, 0, \alpha, 1 - \alpha)$, $\sigma(\cdot \mid 1) = (0, 0, 1 - 2\alpha, 2\alpha)$, $\sigma(3 \mid 3) = \sigma(4 \mid 4) = 1$ (coordinates in the order $0, 1, 3, 4$) is a truth-leaning equilibrium.

## Proof sketch

For 1, the profile in which $t_-$ and $t_0$ send $t_0$ and $t_+$ sends $t_+$, with $\rho(t_0) = \tfrac{(1/2)60 + (1/4)30}{3/4} = 50$, $\rho(t_+) = 90$ and $\rho(t_-) = 30$, satisfies (A), (P), (A0) and (P0); by [Commitment does not help in evidence games](commitment-does-not-help-in-evidence-games.md), part 2, its outcome is the unique optimal mechanism outcome, and by part 3 it is the unique truth-leaning equilibrium outcome. For 2, the profile in which $t_+$ and $t_\pm$ send $t_+$ and $t_-$ and $t_0$ send $t_0$, with $\rho(t_+) = \tfrac{(1/5)102 + (1/20)42}{1/4} = 90$, $\rho(t_0) = 50$, $\rho(t_-) = 30$ and $\rho(t_\pm) = 42$, satisfies the same conditions, giving the first claim in the same way; the pooling profile satisfies (A) and (P), because $\sum_t p_t v(t) = 60$, and its outcome differs from the truth-leaning outcome, so by part 3 it is not truth-leaning. The proof above covers items 1 and 2.

## Depends on

- [Evidence game](evidence-game.md)
- [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md)
- [Truth-leaning equilibrium of an evidence game](truth-leaning-equilibrium-of-an-evidence-game.md)
- [Optimal mechanism outcome of an evidence game](optimal-mechanism-outcome-of-an-evidence-game.md)

## Proof depends on

- [Condition (A0) in an evidence game](condition-a0-in-an-evidence-game.md)
- [Condition (P0) in an evidence game](condition-p0-in-an-evidence-game.md)
- [Commitment does not help in evidence games](commitment-does-not-help-in-evidence-games.md)

## Sources

- S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713: Section I, Examples 1 and 2, and Appendix B.8–B.9, Examples 10 and 11.
