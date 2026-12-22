
# The telephone-line matching rate

For a [telephone-line matching process](process.md), there is a unique [steady state](steady-state.md), with waiting share

$$\frac{v_0}{v} = \frac{\gamma v}{\alpha u + \gamma v},$$

and the [matching rate](matching-rate.md) is

$$m(u, v) = p\, \frac{\alpha u\, \gamma v}{\alpha u + \gamma v}.$$

## Depends on

- [Telephone-line matching process](process.md)
- [Steady state of a telephone-line matching process](steady-state.md)
- [Matching rate of a telephone-line matching process](matching-rate.md)

## Proof depends on

- [Contact rate of a telephone-line matching process](contact-rate.md)

The proof solves one linear equation; it cites no outside theorem.

The balance condition reads $\gamma v = v_0 (\gamma + \alpha u/v)$. Its unique solution is $v_0 = \gamma v^2/(\alpha u + \gamma v)$, which lies in $(0, v)$. Dividing by $v$ gives the waiting share, and multiplying the contact rate $\alpha u\, v_0/v$ by $p$ gives $m$.

## Sources
- M. Stevens, "New microfoundations for the aggregate matching function", *International Economic Review* 48(3):847–868, 2007, <https://doi.org/10.1111/j.1468-2354.2007.00447.x> (version read: the published article, hosted by the Research Institute of Industrial Economics (IFN), <http://ifn.itrak.se/storage/cms/94cf333ec71e4993a89bddd8da2ec713/ca150ebeebd64a77a4b1ac5d2fe6c497/pdf/6C015A1714399E21245F0B663E5960CCAC1862DD/Stevens%20IER%202007.pdf>): Section 2.3, Proposition 1 with (9) and (10), and its proof (p. 854).
