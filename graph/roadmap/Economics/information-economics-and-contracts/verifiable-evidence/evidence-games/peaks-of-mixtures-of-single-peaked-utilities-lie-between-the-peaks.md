# Peaks of mixtures of single-peaked utilities lie between the peaks

In [evidence games](evidence-games-and-truth-leaning-equilibria.md):

1. if $q = \sum_{i=1}^n \lambda_i q_i$ with $\lambda_i > 0$, $\sum_i \lambda_i = 1$ and $q_i \in \Delta(T)$, then $\min_i v(q_i) \le v(q) \le \max_i v(q_i)$;
2. with $x_0 = \min_t v(t)$ and $x_1 = \max_t v(t)$, every $v(q)$ lies in $X = [x_0, x_1]$, and replacing a reward outside $X$ by the nearer endpoint raises every $h_t$;
3. $q \mapsto v(q)$ is continuous on $\Delta(T)$.

## Proof

For 1, $h_q' = \sum_i \lambda_i h_{q_i}'$ is positive below $\min_i v(q_i)$ and negative above $\max_i v(q_i)$, so its sign change $v(q)$ lies between them. Part 2 is part 1 for the point masses, together with $h_t$ increasing below $x_0 \le v(t)$ and decreasing above $x_1 \ge v(t)$. For 3, given $q$ and $\epsilon > 0$, $h_q'(v(q) - \epsilon) > 0 > h_q'(v(q) + \epsilon)$; both values are linear in $q$, so the same strict inequalities hold for $q'$ near $q$, and single-peakedness of $h_{q'}$ then gives $|v(q') - v(q)| < \epsilon$.

## Depends on

- [Evidence games and truth-leaning equilibria](evidence-games-and-truth-leaning-equilibria.md)

## Proof depends on

None: the argument is self-contained.

## Sources

- S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713: Section III.A, the in-betweenness property (1) and the restriction of rewards to $X$; continuity of $v$ is used in Appendix A, where the source derives it from the maximum theorem.
