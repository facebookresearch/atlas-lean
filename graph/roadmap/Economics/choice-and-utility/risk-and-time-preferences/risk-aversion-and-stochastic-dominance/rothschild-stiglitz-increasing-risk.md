# Rothschild–Stiglitz characterization of increasing risk

Rothschild and Stiglitz showed that three notions of one distribution being riskier than another with the same mean coincide: spreading mass to the tails, rejection by all concave utilities, and adding conditional noise.

**Setting.** Fix $a < b$ and random variables $X$, $Y$ with values in $[a,b]$, distribution functions $F$, $G$, and $\mathbb{E}X = \mathbb{E}Y$.

**Theorem (Rothschild and Stiglitz 1970).** The following are equivalent:

1. $G$ differs from $F$ by mean-preserving spreads: $\int_a^x (G(t) - F(t))\,dt \ge 0$ for all $x \in [a,b]$;
2. $\mathbb{E}\,u(X) \ge \mathbb{E}\,u(Y)$ for every concave $u \colon [a,b] \to \mathbb{R}$;
3. on some probability space there are random variables $X'$ and $Z$ with $X'$ distributed as $X$, $X' + Z$ distributed as $Y$, and $\mathbb{E}[Z \mid X'] = 0$ almost surely.

**Remarks.** Concave functions on $[a,b]$ are bounded and measurable, so the expectations exist. Equal means make $\int_a^b (G - F)\,dt = 0$ automatic.

## Depends on

- [Mean-preserving spread](mean-preserving-spread.md)

## Proof depends on

- [Mean-preserving spread](mean-preserving-spread.md)

## Expansion

- For $c \in [a,b]$, $\mathbb{E}\min(X,c) = a + \int_a^c (1 - F(t))\,dt$, so applying 2 to the concave $u(x) = \min(x,c)$ gives 1.
- Every concave $u$ on $[a,b]$ is a limit of affine functions plus nonnegative combinations of $\min(x,c)$; equal means handle the affine part, so 1 implies 2.
- Conditional Jensen applied to $u(X' + Z)$ gives 3 implies 2.
- For 2 implies 3, build the coupling by a Strassen-type martingale construction, or as a limit of compositions of elementary spreads.

## Sources

- [Rothschild, M. and Stiglitz, J. E. (1970). Increasing risk: I. A definition. Journal of Economic Theory 2, 225-243.](https://doi.org/10.1016/0022-0531(70)90038-4)
