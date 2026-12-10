
# Telephone-line matching process

A labor market has $u > 0$ unemployed workers and $v > 0$ vacancies. Each worker completes and sends job applications at Poisson rate $\alpha > 0$, each to a vacancy chosen at random. At each instant a vacancy is either *waiting* for an application or *processing*. Processing ends at Poisson rate $\gamma > 0$, after which the vacancy waits. An application that reaches a waiting vacancy is answered: the worker and the firm make contact, and the vacancy starts processing again. An application that reaches a processing vacancy fails. A contact becomes a match with probability $p \in (0, 1]$.

Applications arrive at each vacancy at rate $\alpha u / v$. A *steady state* is a number $v_0 \in [0, v]$ of waiting vacancies whose inflow and outflow balance:

$$\gamma\, (v - v_0) = \frac{\alpha u}{v}\, v_0.$$

The *contact rate* is $\alpha u\, v_0/v$, the rate at which applications reach waiting vacancies, and the *matching rate* is $m = p\, \alpha u\, v_0/v$.

## Depends on

None: the definition is stated directly in terms of rates; it uses no other page of the graph.

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- M. Stevens, "New microfoundations for the aggregate matching function", *International Economic Review* 48(3):847–868, 2007, <https://doi.org/10.1111/j.1468-2354.2007.00447.x> (version read: the published article, hosted by the Research Institute of Industrial Economics (IFN), <http://ifn.itrak.se/storage/cms/94cf333ec71e4993a89bddd8da2ec713/ca150ebeebd64a77a4b1ac5d2fe6c497/pdf/6C015A1714399E21245F0B663E5960CCAC1862DD/Stevens%20IER%202007.pdf>): Section 2.2, the telephone-line matching technology (pp. 853–854), and the flow balance in the proof of Proposition 1 (p. 854). In the source $p = p(z)$ is the probability that a contact's productivity exceeds the reservation productivity $z$; this page takes $p$ as given.
