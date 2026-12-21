# Relation-to-stream operators (Istream, Dstream, Rstream)

Let $R$ be a [time-varying relation](streams-and-time-varying-relations.md) over a finite schema $U$
on the time domain $\mathbb{N}$. For each $\tau \in \mathbb{N}$, define the predecessor bag relation
$R_{\mathrm{prev}}(\tau)$ on $U$ to be the empty bag relation $0$ when $\tau = 0$ and
$R(\tau - 1)$ when $\tau \ge 1$ (corresponding to the convention $R(-1) = \emptyset$).

The three CQL **relation-to-stream operators** map $R$ to
[streams](streams-and-time-varying-relations.md) over the same schema $U$ whose multiplicities at
each $(s, \tau) \in \operatorname{Tup}(U) \times \mathbb{N}$ are defined as follows, where
subtraction inside $\max(0, \cdot)$ is integer subtraction (equivalently truncated subtraction
$\mathbin{\dot{-}}$ on $\mathbb{N}$ for bag difference):

1. **Insert stream** $\mathrm{Istream}(R)$:

    $$m_{\mathrm{Istream}(R)}(s, \tau) = \max(0, R(\tau)(s) - R_{\mathrm{prev}}(\tau)(s))$$

    (at $\tau = 0$, $m_{\mathrm{Istream}(R)}(s, 0) = R(0)(s)$).

2. **Delete stream** $\mathrm{Dstream}(R)$:

    $$m_{\mathrm{Dstream}(R)}(s, \tau) = \max(0, R_{\mathrm{prev}}(\tau)(s) - R(\tau)(s))$$

    (at $\tau = 0$, $m_{\mathrm{Dstream}(R)}(s, 0) = 0$).

3. **Relation stream** $\mathrm{Rstream}(R)$:

    $$m_{\mathrm{Rstream}(R)}(s, \tau) = R(\tau)(s).$$

## Depends on

- [Streams and time-varying relations](streams-and-time-varying-relations.md)

## Proof depends on

None.

## Sources

- A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic foundations and query
  execution*, The VLDB Journal 15(2) (2006), 121–142, §6.3 (p. 128),
  doi:10.1007/s00778-004-0147-z.
  <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
- A. Arasu and J. Widom, *A denotational semantics for continuous queries over streams and
  relations*, ACM SIGMOD Record 33(3) (2004), 6–11, §3.3 (Figure 5),
  doi:10.1145/1031570.1031572.
- T. Griffin and L. Libkin, *Incremental maintenance of views with duplicates*, Proceedings of the
  1995 ACM SIGMOD International Conference on Management of Data (SIGMOD '95), 328–339, §2.1
  (bag difference $\mathbin{\dot{-}}$), doi:10.1145/223784.223849.
  <https://homepages.inf.ed.ac.uk/libkin/papers/sigmod95.pdf>
