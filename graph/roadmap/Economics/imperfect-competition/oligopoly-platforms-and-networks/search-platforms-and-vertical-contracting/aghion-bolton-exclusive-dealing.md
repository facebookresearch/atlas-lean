# Aghion-Bolton contracts as entry barrier

An incumbent seller and a buyer can sign a contract with liquidated damages that acts as an entry fee, extracting surplus from a more efficient entrant; the optimal contract blocks some efficient entry and raises the incumbent's expected profit.

**Setting.** One buyer values one unit at $1$. The incumbent has unit cost $1/2$. A potential entrant's unit cost $c_E$ is uniform on $[0,1]$ and unknown when contracting. A contract $(p,d)$ obliges the buyer to pay $p$ to the incumbent for the unit, or $d$ in damages if it buys from the entrant instead. After $c_E$ is drawn and with a contract in place, the entrant enters and serves the buyer iff it can earn a positive profit at the price $p-d$, which it then charges; the buyer switches when indifferent and accepts a contract that gives it its reservation utility. Without a contract, entry occurs iff $c_E<1/2$: the entrant then charges $1/2$ and the incumbent earns nothing, while without entry the incumbent charges $1$. This gives the buyer expected surplus $1/4$.

**Theorem (Aghion and Bolton 1987).** Among contracts the buyer accepts, the incumbent's expected profit is maximized by

$$
p=\frac34,\qquad d=\frac12,
$$

giving expected profit $5/16$, above the no-contract profit $1/4$. Entry then occurs iff $c_E<1/4$, so entry by a more efficient entrant with $1/4\le c_E<1/2$ is blocked.

## Depends on

None.

## Proof depends on

None.

## Proof

With the contract, the buyer pays $p$ in total whether or not entry occurs, so acceptance requires $1-p\ge 1/4$, that is $p\le 3/4$. Writing $x=p-d\in[0,1]$ for the entry threshold (outside this range the entry probability is clipped to $0$ or $1$ and nothing is gained), incumbent profit is $(p-1/2)(1-x)+dx$. At $p=3/4$ this equals $\tfrac14(1-x)+(\tfrac34-x)x$, maximized at $x=1/4$, so $d=1/2$ and profit $3/16+2/16=5/16$. Profit is increasing in $p$ for each $x$, so $p=3/4$ is optimal.

## Sources

- Philippe Aghion and Patrick Bolton, Contracts as a barrier to entry, American Economic Review 77(3) (1987), 388-401.
- Survey treatment: [Rey and Tirole (2007), A primer on foreclosure, Handbook of Industrial Organization vol. 3](https://doi.org/10.1016/s1573-448x(06)03033-0)
- Related exclusive-dealing record: [Segal and Whinston (2000), Naked exclusion: comment](https://doi.org/10.1257/aer.90.1.296)
