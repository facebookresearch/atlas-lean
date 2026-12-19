# Monotone security

A monotone security is a claim on a nonnegative cash flow that respects limited liability for both holder and issuer and whose payoff, like the residual left to the issuer, never decreases as the cash flow grows.

**Setting.** A firm generates a cash flow $X\ge 0$ taking values in $[0,\infty)$.

**Definition (monotone security).** A security is a Borel function $s:[0,\infty)\to\mathbb{R}$ with

$$
0\le s(x)\le x\quad\text{for all }x\ge 0,
$$

such that both $x\mapsto s(x)$ and $x\mapsto x-s(x)$ are nondecreasing. Equivalently, $s(0)=0$ and $0\le s(x')-s(x)\le x'-x$ whenever $0\le x\le x'$, so $s$ is nondecreasing and $1$-Lipschitz.

**Examples.** Standard debt with face value $D\ge 0$ is $s_D(x)=\min(x,D)$; an equity share is $s(x)=\alpha x$ with $\alpha\in[0,1]$; levered equity $s(x)=\max(x-D,0)$ is also monotone. The condition $s(0)=0$ follows from $0\le s(0)\le 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [C. Nachman, T. H. Noe, Optimal Design of Securities under Asymmetric Information, Review of Financial Studies 7 (1994) 1–44](https://doi.org/10.1093/rfs/7.1.1)
- [P. DeMarzo, D. Duffie, A Liquidity-based Model of Security Design, Econometrica 67 (1999) 65–99](https://doi.org/10.1111/1468-0262.00004)
