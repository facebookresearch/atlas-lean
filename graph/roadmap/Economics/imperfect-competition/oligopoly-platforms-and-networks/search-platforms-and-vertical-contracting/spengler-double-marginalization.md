# Spengler double marginalization

When an upstream monopolist sells through a downstream monopolist at a linear wholesale price, each adds its own markup, so the retail price is higher, output lower, and total chain profit lower than under vertical integration.

**Setting.** A vertical chain with one upstream firm (unit cost $c\ge 0$) and one downstream firm (unit conversion cost $d\ge 0$), linear inverse demand $P(Q)=a-bQ$ with $b>0$ and $a>c+d$, and a linear wholesale tariff $T(q)=wq$ chosen by the upstream firm before the downstream firm sets its quantity.

**Theorem (Spengler 1950).** The subgame-perfect outcome has $w^*=(a+c-d)/2$ and retail price

$$
p^{s}=\frac{3a+c+d}{4}>p^{I}=\frac{a+c+d}{2},
$$

where $p^I$ is the integrated price. Total chain profit is $3(a-c-d)^2/(16b)$, strictly below the integrated profit $(a-c-d)^2/(4b)$, and consumer surplus is also strictly lower.

## Depends on

- [Upstream-downstream vertical chain](vertical-chain-model.md)

## Proof depends on

None.

## Proof

Given $w$, the downstream firm chooses $Q(w)=\max\{0,(a-w-d)/(2b)\}$. Wholesale prices at or above $a-d$ earn zero, whereas the candidate interior wholesale price gives strictly positive profit. The upstream firm maximizes $(w-c)Q(w)$, giving $w^*=(a+c-d)/2$ and $Q^s=(a-c-d)/(4b)$, so $p^s=a-bQ^s=(3a+c+d)/4$. Upstream profit is $(a-c-d)^2/(8b)$ and downstream profit $b(Q^s)^2=(a-c-d)^2/(16b)$. The integrated firm chooses $Q^I=(a-c-d)/(2b)=2Q^s$, earning $(a-c-d)^2/(4b)$. Then $p^s-p^I=(a-c-d)/4>0$, and consumer surplus $b Q^2/2$ is lower at $Q^s<Q^I$.

## Sources

- Joseph J. Spengler, Vertical integration and antitrust policy, Journal of Political Economy 58(4) (1950), 347-352: [doi:10.1086/256964](https://doi.org/10.1086/256964)
