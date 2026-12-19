# Time-based sliding window

Let $S$ be a [stream](streams-and-time-varying-relations.md) over a finite schema $U$ on the time
domain $\mathbb{N}$, with multiplicity function
$m_S : \operatorname{Tup}(U) \times \mathbb{N} \to \mathbb{N}$.

For a range parameter $\omega \in \mathbb{N}$, the closed **time-based sliding window**
$S\,[\mathrm{Range}\;\omega]$ is the time-varying relation $R$ over $U$ whose instantaneous bag
relation at each instant $\tau \in \mathbb{N}$ assigns to every tuple $s \in \operatorname{Tup}(U)$
the multiplicity

$$R(\tau)(s) = \sum_{\substack{t \in \mathbb{N} \\ \max(0, \tau - \omega) \le t \le \tau}} m_S(s, t),$$

where $\tau - \omega$ denotes integer subtraction (equivalently $\tau \mathbin{\dot{-}} \omega \le t \le \tau$
under truncated subtraction on $\mathbb{N}$). Both endpoints of the interval are included.

Two special cases are defined in the same notation:

- the **Now window** ($\omega = 0$), written $S\,[\mathrm{Now}]$, given by
  $R(\tau)(s) = m_S(s, \tau)$ for all $\tau \in \mathbb{N}$ and $s \in \operatorname{Tup}(U)$;
- the **Unbounded window** ($\omega = \infty$), written $S\,[\mathrm{Range\;Unbounded}]$, given by
  $R(\tau)(s) = \sum_{t = 0}^{\tau} m_S(s, t)$ for all $\tau \in \mathbb{N}$ and
  $s \in \operatorname{Tup}(U)$.

## Depends on

- [Streams and time-varying relations](streams-and-time-varying-relations.md)

## Proof depends on

None.

## Sources

- A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic foundations and query
  execution*, The VLDB Journal 15(2) (2006), 121–142, §6.1.1 (p. 126, written with range parameter
  $T$), doi:10.1007/s00778-004-0147-z.
  <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
- A. Arasu and J. Widom, *A denotational semantics for continuous queries over streams and
  relations*, ACM SIGMOD Record 33(3) (2004), 6–11, §3.3 (Figure 5),
  doi:10.1145/1031570.1031572.
