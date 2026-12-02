# Founder's choice between family and professional management

A founder owns a firm and decides at date $0$ whether to keep management in the family or hire a professional manager, sells a fraction $1 - \alpha$ of the shares to dispersed risk-neutral shareholders and keeps $\alpha \in [0, 1]$, and, if he hires a professional, offers the manager a wage $w v_M$. Under family management revenues are $v_F$ and the founder also enjoys an amenity potential $B$; under a professional manager revenues are $v_M$, and $c$ is the manager's outside utility net of any amenity from running the firm. The family's outside option is $0$, and $v_M - c > v_F$.

The party in control chooses a fraction $\phi$ of revenues to divert as private benefits $\phi v_i$, paying out $(1 - \phi)v_i$; the law caps diversion at $\bar\phi \in [0, 1]$, lower $\bar\phi$ meaning stronger legal protection. Under a professional manager the founder chooses at date $2$ a monitoring intensity $m \in [0, 1]$ at cost $k m^2/2$, $k > 0$, which reduces the manager's private benefits by $m v_M$; the founder does not share in private benefits. The manager holds no shares, so at date $3$ his payoff $w v_M + (\phi - m)v_M$ increases in $\phi$ and he diverts $\phi = \bar\phi$; he accepts at date $1$ if his wage and private benefits reach $c$, which is $(w + \bar\phi - m)v_M \ge c$.

The founder's welfare is the value of his retained block plus the proceeds from selling $1 - \alpha$ shares at their fair value, plus $B$ under family management. Under family management, after the sale his date-$3$ payoff $\alpha(1 - \phi)v_F + \phi v_F = \alpha v_F + (1 - \alpha)\phi v_F$ increases in $\phi$ when $\alpha < 1$, so he diverts $\phi = \bar\phi$ (when $\alpha = 1$ every $\phi$ gives him the same payoff), and his welfare is $V^{NS} = \alpha(1 - \phi)v_F + \phi v_F + (1 - \alpha)(1 - \phi)v_F + B$. Under a professional manager it is $V^S = (1 - w - \bar\phi + m)v_M - k m^2/2$, with the monitoring level $m = \min\{\bar\phi, \alpha v_M/k\}$, subject to the manager's participation: at date $2$ the founder maximizes $\alpha(1 - w - \bar\phi + m)v_M - k m^2/2$ over $m \in [0, \bar\phi]$, since monitoring beyond $\bar\phi$ has no effect when the law already shields $(1 - \bar\phi)v_M$, and this concave quadratic in $m$ has unconstrained maximizer $\alpha v_M/k \ge 0$. Parameters satisfy $v_M/k + c/v_M < 1$.

## Depends on

No page of this wiki. The definition uses only standard objects: fair pricing of shares, quadratic monitoring costs and maximizers of real functions.

## Proof depends on

None: this page is a definition and has no proof.

## Sources

- M. Burkart, F. Panunzi and A. Shleifer, "Family Firms", *Journal of Finance* 58(5):2167–2201, 2003, [doi:10.1111/1540-6261.00601](https://doi.org/10.1111/1540-6261.00601), Section I (timing, Assumption 1, the diversion and monitoring technology) and Section II.A–B (the founder's welfare, the monitoring choice, the participation constraint and Assumption 2); locators refer to the accepted manuscript deposited by the authors’ institution.
