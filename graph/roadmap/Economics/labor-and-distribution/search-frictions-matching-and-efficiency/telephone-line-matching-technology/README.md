
# Telephone-line matching technology

Stevens derives an aggregate matching function from an explicit process: workers send applications at a rate, vacancies take time to process each one, and applications that reach a busy vacancy fail. In the steady state the matching rate is $p\, \alpha u \gamma v/(\alpha u + \gamma v)$, increasing, concave and with constant returns, with input-augmenting search intensities. Here the process is defined, its steady-state matching rate is derived, and its shape is established. The source's labor-market equilibrium with optimal search intensities (its Propositions 2–4), including conditions under which the matching function is Cobb–Douglas, is a planned statement of this card, still to break down.

## Idea

Balancing the flows of vacancies between waiting and processing gives the share of vacancies that can answer, and the matching rate is the application rate times that share. The result is half the harmonic mean of the application rate and the processing rate, which inherits concavity and constant returns from the harmonic mean.

## Statements

- [The telephone-line matching rate](the-telephone-line-matching-rate.md)
- [The telephone-line matching function is concave with constant returns](the-telephone-line-matching-function-is-concave-with-constant-returns.md)
- [Telephone-line matching process](process.md): the parameters and their bounds
- [Arrival rate of applications at a vacancy](arrival-rate.md)
- [Steady state of a telephone-line matching process](steady-state.md)
- [Contact rate of a telephone-line matching process](contact-rate.md)
- [Matching rate of a telephone-line matching process](matching-rate.md)

## Remarks

A labor market has $u > 0$ unemployed workers and $v > 0$ vacancies. Each worker completes and sends job applications at Poisson rate $\alpha > 0$, each to a vacancy chosen at random. At each instant a vacancy is either *waiting* for an application or *processing*. Processing ends at Poisson rate $\gamma > 0$, after which the vacancy waits. An application that reaches a waiting vacancy is answered: the worker and the firm make contact, and the vacancy starts processing again. An application that reaches a processing vacancy fails. A contact becomes a match with probability $p \in (0, 1]$.

The working paper's matching rate is the rate of meetings, with no match probability: $m(u, v, \alpha, \gamma) = \frac{\alpha\gamma u v}{\alpha u + \gamma v}$ (Eq. (18)) (not read; unverified). The match probability $p$ and the matching rate $m = p\, \alpha u\, v_0/v$ follow the published version, not read here; this page takes $p$ as given.

## Sources
- M. Stevens, "New microfoundations for the aggregate matching function", *International Economic Review* 48(3):847–868, 2007, <https://doi.org/10.1111/j.1468-2354.2007.00447.x>
- M. Stevens, "New microfoundations for the aggregate matching function, with empirical and theoretical implications", working paper, Oxford University Department of Economics and Lincoln College, April 2002: Section 3, "The Matching Technology", for the telephone-line process, open and busy vacancies, the rates $\alpha$ and $\gamma$, the arrival rate $\alpha u/v$ at each vacancy and the flow balance (Eq. (17)) (not read; unverified).
