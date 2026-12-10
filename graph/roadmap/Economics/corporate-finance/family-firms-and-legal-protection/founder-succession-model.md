# Founder's choice between family and professional management

A founder owns a firm and decides at date $0$ whether to keep management in the family or hire a professional manager, sells a fraction $1 - \alpha$ of the shares to dispersed risk-neutral shareholders and keeps $\alpha \in [0, 1]$, and, if he hires a professional, offers the manager a wage $w v_M$. Under family management revenues are $v_F$ and the founder also enjoys an amenity potential $B$; under a professional manager revenues are $v_M$, and $c$ is the manager's outside utility net of any amenity from running the firm. The family's outside option is $0$, and $v_M - c > v_F$.

The party in control chooses a fraction $\phi$ of revenues to divert as private benefits $\phi v_i$, paying out $(1 - \phi)v_i$; the law caps diversion at $\bar\phi \in [0, 1]$, lower $\bar\phi$ meaning stronger legal protection. Under a professional manager the founder chooses at date $2$ a monitoring intensity $m \in [0, 1]$ at cost $k m^2/2$, $k > 0$, which reduces the manager's private benefits by $m v_M$; the founder does not share in private benefits. The manager holds no shares; when $v_M \ge 0$ and monitoring is at most his diversion, $m \le \phi$, his date-$3$ payoff is $w v_M + (\phi - m)v_M$. He accepts at date $1$ if his wage and private benefits at the legal cap reach $c$; when $v_M \ge 0$ and $m \le \bar\phi$, that is, if $(w + \bar\phi - m)v_M \ge c$.

The founder's welfare is the value of his retained block plus the proceeds from selling $1 - \alpha$ shares at their fair value, plus $B$ under family management. Under family management, if the family diverts $\phi$, his date-$3$ payoff after the sale is $\alpha(1 - \phi)v_F + \phi v_F = \alpha v_F + (1 - \alpha)\phi v_F$ and his welfare is $V^{NS} = \alpha(1 - \phi)v_F + \phi v_F + (1 - \alpha)(1 - \phi)v_F + B$. Under a professional manager it is $V^S = (1 - w - \bar\phi + m)v_M - k m^2/2$, subject to the manager's participation, where at date $2$ the founder chooses $m \in [0, \bar\phi]$ to maximize $\alpha(1 - w - \bar\phi + m)v_M - k m^2/2$, since monitoring beyond $\bar\phi$ has no effect when the law already shields $(1 - \bar\phi)v_M$; if $v_M \ge 0$, this concave quadratic in $m$ has unconstrained maximizer $\alpha v_M/k \ge 0$, so that the monitoring level is $m = \min\{\bar\phi, \alpha v_M/k\}$. Parameters satisfy $v_M/k + c/v_M < 1$.

## Remarks

Burkart, Panunzi and Shleifer state no sign for the revenues $v_F$ and $v_M$: besides $k > 0$ (p. 10), they assume $v_M - c > v_F$ (Assumption 1, p. 7) and $v_M/k + c/v_M < 1$ (Assumption 2, p. 16), and note that $m \in [0, 1]$ implies $k \ge v_M$ (footnote 7, p. 43) and that their analysis assumes $\bar\phi + w < 1$ (footnote 6, p. 43). They state that the founder, unless he owns all the shares, extracts the legal upper bound $\bar\phi$ (p. 12), his date-$3$ payoff $\alpha v_F + (1 - \alpha)\phi v_F$ increasing in $\phi$ when $\alpha < 1$ (when $\alpha = 1$ every $\phi$ gives him the same payoff), and that the professional manager strictly prefers to extract his private benefits (p. 14), so that he diverts $\phi = \bar\phi$. Neither payoff formula presupposes a sign, but the first claim needs $v_F > 0$ and the second $v_M > 0$. With $v_F = -1$, $v_M = 2$, $c = 0$, $k = 4$ and $\alpha = \bar\phi = 1/2$, both assumptions hold, yet raising diversion from $0$ to $\bar\phi$ lowers the family's date-$3$ payoff from $-1/2$ to $-3/4$. With $v_F = -2$, $v_M = -1$, $c = 0$, $k = 4$ and $\bar\phi = 1/2$, both assumptions hold, yet with no monitoring ($m = 0$) the source's discretion $\max\{0, (\bar\phi - m)v_M\}$ is $0$, so the manager's date-$3$ payoff is $w v_M$ whatever he diverts and he does not strictly prefer $\phi = \bar\phi$. The counterexamples are derived here, not stated in the source.

**The source's version.** "The founder monitoring with intensity m can control the use of an additional fraction m (or at most $\bar\phi$) of $v_M$. … The professional manager then has discretion over $\max\{0, (\bar\phi - m)v_M\}$ in resources." (§II.B, p. 14).

The source takes the monitoring intensity $m$ in $[0, 1]$ (p. 10) and states that $m = \min\{\bar\phi, \alpha v_M/k\}$ weakly increases with the block size (p. 15), and its footnote 7 (p. 43) reads $m \in [0, 1]$ as implying $k \ge v_M$; both presuppose $v_M \ge 0$; the statement makes that hypothesis explicit.

## Expansion

Statement prerequisites:

No page of this wiki. The definition uses only standard objects: fair pricing of shares, quadratic monitoring costs and maximizers of real functions.

Proof prerequisites:

None: this page is a definition and has no proof.

## Sources

- M. Burkart, F. Panunzi and A. Shleifer, "Family Firms", *Journal of Finance* 58(5):2167–2201, 2003, [doi:10.1111/1540-6261.00601](https://doi.org/10.1111/1540-6261.00601), locators refer to the authors' accepted manuscript at LSE Research Online, eprint 69549, <http://eprints.lse.ac.uk/69549/>: Section I (timing, Assumption 1, the diversion and monitoring technology, pp. 6–10) and Section II.A–B (the founder's welfare, the monitoring choice, the participation constraint and Assumption 2, pp. 12–16).
