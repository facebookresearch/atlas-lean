# Inflation-sensitive revenue rules out the trap

In the setting of [inflation dynamics near the two steady states](inflation-dynamics-near-the-two-steady-states.md), let real total government liabilities $a$ evolve by

$$\dot a = \bigl[R(\pi) - \pi - \alpha(\pi)\bigr]a,\qquad a(0) = A(0)/P(0) > 0,$$

where $\alpha$ is continuous and increasing and $\tau + Rm = \alpha(\pi)a$ is consolidated government revenue. Let the transversality condition be

$$\lim_{t\to\infty}\exp\Bigl\{-\int_0^t[R(\pi(s)) - \pi(s)]ds\Bigr\}a(t) = 0 .$$

Suppose $\alpha(\pi^*) > 0$ and $\alpha(\pi^L) < 0$. Then:

1. the constant path $\pi \equiv \pi^*$ satisfies the transversality condition;
2. no inflation path with $\pi(t) \to \pi^L$ satisfies it.

The rule $\dot A/A = k$ with $R(\pi^L) < k < R(\pi^*)$ is the case $\alpha(\pi) = R(\pi) - k$. The balanced-budget rule $\alpha = R$ satisfies $\alpha(\pi^*) > 0$ but, as $R(\pi^L) > 0$, not
$\alpha(\pi^L) < 0$.

*Proof.* Solving the linear equation for $a$, the discounted value in the transversality condition equals $a(0)\exp\{-\int_0^t\alpha(\pi(s))ds\}$.

- *Constant path.* For $\pi \equiv \pi^*$ this is $a(0)e^{-\alpha(\pi^*)t} \to 0$.
- *Path to the trap.* If $\pi(t) \to \pi^L$, then $\alpha(\pi(s)) \to \alpha(\pi^L) < 0$ by continuity, so $\int_0^t\alpha(\pi(s))ds \to -\infty$ and the expression tends to $+\infty$, since $a(0) > 0$.
- *The special rules.* For the money-growth rule, $\dot A/A = \dot a/a + \pi = k$ with the government budget gives $\tau + Rm = (R(\pi) - k)a$. The balanced-budget rule is
  $\tau + Rm = R(\pi)a$. $\square$

The source states these results in its Section V.A. Its monetary regime-switch remedies (Section VI) and the case $R(\pi^L) = 0$ treated in its Appendix are not
stated here. The proof is this page's own.

## Depends on

- [Inflation dynamics near the two steady states](inflation-dynamics-near-the-two-steady-states.md)

## Proof depends on

None.

## Sources

- J. Benhabib, S. Schmitt-Grohé and M. Uribe, "Avoiding liquidity traps", *Journal of Political Economy* 110(3):535–563, 2002, <https://doi.org/10.1086/339713>, Section II.C, equations (16)–(17) (printed p.544), and Section V.A, equations (18)–(25) (printed pp.547–550).
