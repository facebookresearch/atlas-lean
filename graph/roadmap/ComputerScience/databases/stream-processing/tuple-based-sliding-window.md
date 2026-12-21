# Tuple-based sliding window

Let $S$ be a [stream](streams-and-time-varying-relations.md) over a finite schema $U$ on the time
domain $\mathbb{N}$, with multiplicity function
$m_S : \operatorname{Tup}(U) \times \mathbb{N} \to \mathbb{N}$. For each $t \in \mathbb{N}$, write
$|S\text{ at }t| = \sum_{s \in \operatorname{supp}(S\text{ at }t)} m_S(s, t)$ for the total number
of elements of $S$ with timestamp $t$, and write $k(\tau) = \sum_{t = 0}^{\tau} |S\text{ at }t|$ for
the total number of elements of $S$ up to $\tau$.

Fix a positive integer $N \in \mathbb{N}$ ($N \ge 1$) and a **tie-breaking rule** $\rho$: a
function that, given any finite bag relation $B$ on $U$ and any integer $m \in \mathbb{N}$ with
$0 \le m \le \sum_{s \in \operatorname{supp}(B)} B(s)$, returns a subbag $\rho(B, m)$ of $B$
(satisfying $\rho(B, m)(s) \le B(s)$ for all $s \in \operatorname{Tup}(U)$) of total cardinality
$\sum_{s \in \operatorname{supp}(\rho(B, m))} \rho(B, m)(s) = m$.

The **tuple-based sliding window** of size $N$ with tie-breaking rule $\rho$, denoted
$S\,[\mathrm{Rows}\;N]$, is the time-varying relation $R$ over $U$ defined at each instant
$\tau \in \mathbb{N}$ as follows:

- if $k(\tau) \le N$, then $R(\tau)(s) = \sum_{t = 0}^{\tau} m_S(s, t)$ for every
  $s \in \operatorname{Tup}(U)$;
- if $k(\tau) > N$, let

    $$t^* = \max \left\{ t \in \{0, \dots, \tau\} : \sum_{u = t}^{\tau} |S\text{ at }u| \ge N \right\}, \qquad c_{>} = \sum_{u = t^* + 1}^{\tau} |S\text{ at }u|,$$

    where the empty sum over $u \in \{t^* + 1, \dots, \tau\}$ is $0$ when $t^* = \tau$, and define

    $$R(\tau)(s) = \sum_{u = t^* + 1}^{\tau} m_S(s, u) + \rho(S\text{ at }t^*,\, N - c_{>})(s)$$

    for every $s \in \operatorname{Tup}(U)$.

The unbounded case $N = \infty$, written $S\,[\mathrm{Rows\;Unbounded}]$, is defined by
$R(\tau)(s) = \sum_{t = 0}^{\tau} m_S(s, t)$ for all $\tau \in \mathbb{N}$ and
$s \in \operatorname{Tup}(U)$.

## Depends on

- [Streams and time-varying relations](streams-and-time-varying-relations.md)

## Proof depends on

None.

## Sources

- A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic foundations and query
  execution*, The VLDB Journal 15(2) (2006), 121–142, §6.1.2 (p. 127; ties at the boundary
  timestamp are broken arbitrarily there, which is made explicit here by fixing a time-independent
  tie-breaking rule $\rho$),
  doi:10.1007/s00778-004-0147-z.
  <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
- A. Arasu and J. Widom, *A denotational semantics for continuous queries over streams and
  relations*, ACM SIGMOD Record 33(3) (2004), 6–11, §3.3 (Figure 5 and footnote 1, noting an
  alternative deterministic variant that may return fewer than $N$ elements when timestamps repeat),
  doi:10.1145/1031570.1031572.
