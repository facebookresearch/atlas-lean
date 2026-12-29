# Bellman inequalities for a single bilateral trade

An owner and a nonowner can exchange one unit of an asset for a payment $p\in\mathbb R$ from the nonowner to the owner. For $i\in\{0,1\}$ let $S_i,B_i\in\mathbb R$ be the seller's and buyer's continuation values with $i$ units, before adding any cash transfer. Write $s=S_1-S_0$ and $b=B_1-B_0$ for their reservation values. Measure the payment and both values in the same units.

The following conditions are equivalent:

1. Neither party loses by trading rather than keeping the current holding:

    $$S_0+p\ge S_1,\qquad B_1-p\ge B_0.$$

2. $s\le p\le b$.
3. $s\le b$ and there is a seller's share $q\in[0,1]$ such that $p=(1-q)s+qb$.

For any such share the seller gains $q(b-s)$ and the buyer gains $(1-q)(b-s)$. If $s<b$ the share is unique. If $s=b$ the only mutually acceptable payment is $s$, both parties are indifferent, and every share gives that payment. The comparison holds at one meeting with fixed continuation values.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Hugonnier, B. Lester and P.-O. Weill, [“Frictional Intermediation in Over-the-Counter Markets”](https://www.benjaminrlester.com/_files/ugd/e58250_45175beaad354ded9862af13eb0c718b.pdf), *Review of Economic Studies* 87:1432–1469, 2020, §§2.1–2.2 and 3.1.1, pp. 1436–1438, (3.1)–(3.4). Credit is for the zero-or-one holdings, reservation values and weighted transaction prices only. The paper prices dealer–customer and dealer–dealer trades with gains from trade and interior bargaining weights. The equivalence and gain formulas for a single transfer, including the endpoints and the zero-surplus case, are derived here.
