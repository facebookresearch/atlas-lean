
# Telephone-line matching process

A labor market has $u > 0$ unemployed workers and $v > 0$ vacancies. Each worker completes and sends job applications at Poisson rate $\alpha > 0$, each to a vacancy chosen at random. At each instant a vacancy is either *waiting* for an application or *processing*. Processing ends at Poisson rate $\gamma > 0$, after which the vacancy waits. An application that reaches a waiting vacancy is answered: the worker and the firm make contact, and the vacancy starts processing again. An application that reaches a processing vacancy fails. A contact becomes a match with probability $p \in (0, 1]$.

Applications arrive at each vacancy at rate $\alpha u / v$. A *steady state* is a number $v_0 \in [0, v]$ of waiting vacancies whose inflow and outflow balance:

$$\gamma\, (v - v_0) = \frac{\alpha u}{v}\, v_0.$$

The *contact rate* is $\alpha u\, v_0/v$, the rate at which applications reach waiting vacancies, and the *matching rate* is $m = p\, \alpha u\, v_0/v$.

## Remarks

The working paper's matching rate is the rate of meetings, with no match probability: "Since this expression is the probability of any individual application encountering an open vacancy, the total number of successful meetings per unit time – that is the matching rate – is given by" $m(u, v, \alpha, \gamma) = \frac{\alpha\gamma u v}{\alpha u + \gamma v}$ (Eq. (18), typeset here from the copy). There, a firm that finishes processing an application "either enters into the match (if it is sufficiently productive) or rejects the application and waits for further calls" (Section 3). The match probability $p$ and the matching rate $m = p\, \alpha u\, v_0/v$ follow the published version, not read here; this page takes $p$ as given.

## Depends on

None: the definition is stated directly in terms of rates; it uses no other page of the graph.

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- M. Stevens, "New microfoundations for the aggregate matching function, with empirical and theoretical implications", working paper, Oxford University Department of Economics and Lincoln College, April 2002 (IZA seminar copy, <http://legacy.iza.org/iza/en/papers/Stevens160402.pdf>): Section 3, "The Matching Technology", for the telephone-line process, open and busy vacancies, the rates $\alpha$ and $\gamma$, the arrival rate $\alpha u/v$ at each vacancy and the flow balance (Eq. (17)). Version read.
- M. Stevens, "New microfoundations for the aggregate matching function", *International Economic Review* 48(3):847–868, 2007, <https://doi.org/10.1111/j.1468-2354.2007.00447.x>: the published version, not read here.
