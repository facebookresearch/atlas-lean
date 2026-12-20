# Welfare is single-peaked in the degree of discrimination

In [discrimination with a bounded price difference](price-difference-constrained-discrimination.md), with weak market
$w$, strong market $s$, interval $J$, demands $q_k$, profit functions $\pi_k$, consumer surpluses $CS_k$ and
$r^* = p_s^* - p_w^*$, suppose that each $q_k$ is integrable on $[x, \infty)$ for every $x \in J$, that each $q_k''$ is
continuous on $J$, and that each welfare-to-curvature ratio $z_k$ of the
[increasing ratio condition](increasing-ratio-condition.md) is differentiable on $J$ with $z_k' > 0$. Let $p_w(r)$, $p_s(r)$
be the [price paths as the price gap is relaxed](price-paths-as-the-price-gap-is-relaxed.md), extended by
$p_w(r^*) = p_w^*$, and $W(r) = \sum_k \bigl(CS_k(p_k(r)) + \pi_k(p_k(r))\bigr)$ for $r \in [0, r^*]$. Then:

1. if $\hat r \in (0, r^*)$ and $W'(\hat r) = 0$, then $W'$ is differentiable at $\hat r$ and $W''(\hat r) < 0$;
2. $W'$ vanishes at most once on $(0, r^*)$; so either $W$ is strictly monotone on $[0, r^*]$, or there is $\hat r \in (0, r^*)$
   such that $W$ is strictly increasing on $[0, \hat r]$ and strictly decreasing on $[\hat r, r^*]$.

**The two factors.** By
[the marginal welfare effect and the welfare-to-curvature ratios](welfare-effect-and-the-ratio-difference.md),
$W'(r) = A(r)\,D(r)$ on $(0, r^*)$, where $A(r) = -\pi_w''\pi_s''/(\pi_w'' + \pi_s'') > 0$, with $\pi_w''$ at $p_w(r)$ and
$\pi_s''$ at $p_s(r)$, and $D(r) = z_w(p_w(r)) - z_s(p_s(r))$. The price paths are differentiable, hence continuous, on
$(0, r^*)$; $\pi_k'' = 2q_k' + (p - c)q_k''$ is continuous on $J$ because $q_k''$ is; so $A$ is continuous on $(0, r^*)$. By
the chain rule $D$ is differentiable on $(0, r^*)$ with $D' = z_w'(p_w)\,p_w' - z_s'(p_s)\,p_s'$, and $D' < 0$ because
$z_k' > 0$, $p_w' < 0$ and $p_s' > 0$. **Part 1.** If $W'(\hat r) = 0$ then $D(\hat r) = 0$, since $A > 0$. For $r \ne \hat r$ near
$\hat r$,

$$\bigl(W'(r) - W'(\hat r)\bigr)/(r - \hat r) = A(r)\,\bigl(D(r) - D(\hat r)\bigr)/(r - \hat r),$$

which tends to
$A(\hat r)\,D'(\hat r) < 0$ by the continuity of $A$ at $\hat r$. **Part 2.** $W' = AD$ is continuous on $(0, r^*)$. Suppose
$W'(r_1) = W'(r_2) = 0$ with $r_1 < r_2$. By part 1, $W' < 0$ on some interval $(r_1, r_1 + \epsilon)$, so the set of zeros of
$W'$ in $[r_1 + \epsilon, r_2]$ is nonempty and closed; let $r_3$ be its least element. Then $W'$ has no zero in $(r_1, r_3)$
and is negative near $r_1$, so it is negative on $(r_1, r_3)$ by the intermediate value theorem; but part 1 at $r_3$ makes
$W' > 0$ just to the left of $r_3$, a contradiction. If $W'$ has no zero on $(0, r^*)$, it has one sign there by the
intermediate value theorem; if it has the single zero $\hat r$, part 1 and the same theorem give $W' > 0$ on $(0, \hat r)$ and
$W' < 0$ on $(\hat r, r^*)$. $W$ is continuous on $[0, r^*]$, as shown for
[Proposition 1](discrimination-reduces-welfare-when-strong-demand-is-at-least-as-convex.md), and the mean value theorem
on subintervals gives the monotonicity.

## Depends on

- [Price paths as the price gap is relaxed](price-paths-as-the-price-gap-is-relaxed.md)
- [Increasing ratio condition](increasing-ratio-condition.md)
- [Marginal welfare effect and the welfare-to-curvature ratios](welfare-effect-and-the-ratio-difference.md)

## Proof depends on

- [Discrimination reduces welfare when strong-market demand is at least as convex](discrimination-reduces-welfare-when-strong-demand-is-at-least-as-convex.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section II, the Lemma ("Given the IRC, if
  there exists $\hat r$ such that $W'(\hat r) = 0$ then $W''(\hat r) < 0$"), its proof (differentiating (5), with
  $z_w'p_w' < 0$, $z_s'p_s' > 0$ and $z_w = z_s$ where $W' = 0$), and the paragraph after it ("The IRC therefore implies
  that $W(r)$ is strictly quasi-concave, and thus is monotonic in $r$ or has a single interior peak"). The source's
  proof differentiates the coefficient $-\pi_w''\pi_s''/(\pi_w'' + \pi_s'')$, which needs $\pi_k''$ differentiable along the
  path; this page needs only its continuity, through the continuity of $q_k''$, because the coefficient multiplies a
  factor that vanishes at $\hat r$. The differentiability of $z_k$ with $z_k' > 0$ is the property the source's proof uses,
  as the [increasing ratio condition](increasing-ratio-condition.md) page records; it and the continuity of $q_k''$ are
  hypotheses stated by this page.
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
