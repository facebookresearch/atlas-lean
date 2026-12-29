# Partitioned sliding window

Let $S$ be a [stream](streams-and-time-varying-relations.md) over a finite schema $U$ on the time
domain $\mathbb{N}$, with multiplicity function
$m_S : \operatorname{Tup}(U) \times \mathbb{N} \to \mathbb{N}$. Fix a subset of partitioning
attributes $K \subseteq U$, a positive integer $N \in \mathbb{N}$ ($N \ge 1$), and a tie-breaking
rule $\rho$ on finite bag relations over $U$ (as in
[Tuple-based sliding window](tuple-based-sliding-window.md)).

For each key tuple $v \in \operatorname{Tup}(K)$, let $S_v$ be the substream of $S$ over schema $U$
defined by

$$m_{S_v}(s, t) = \begin{cases} m_S(s, t) & \text{if } s|_K = v, \\ 0 & \text{otherwise}, \end{cases}$$

where $s|_K \in \operatorname{Tup}(K)$ is the restriction of $s$ to $K$, and let
$R_v = S_v\,[\mathrm{Rows}\;N]$ be the [tuple-based sliding window](tuple-based-sliding-window.md)
of size $N$ with tie-breaking rule $\rho$ applied to $S_v$.

The **partitioned sliding window** $S\,[\mathrm{Partition\;By}\;K\;\mathrm{Rows}\;N]$ with
tie-breaking rule $\rho$ is the time-varying relation $R$ over $U$ whose instantaneous bag relation
at each instant $\tau \in \mathbb{N}$ is the bag union of the instantaneous relations $R_v(\tau)$
over the finitely many keys $v \in \operatorname{Tup}(K)$ occurring as $s|_K$ for tuples $s$ in
$S$ up to $\tau$; equivalently, for every tuple $s \in \operatorname{Tup}(U)$,

$$R(\tau)(s) = R_{s|_K}(\tau)(s).$$

## Depends on

- [Streams and time-varying relations](streams-and-time-varying-relations.md)
- [Tuple-based sliding window](tuple-based-sliding-window.md)

## Proof depends on

None.

## Sources

- A. Arasu, S. Babu and J. Widom, *The CQL continuous query language: semantic foundations and query
  execution*, The VLDB Journal 15(2) (2006), 121–142, §6.1.3 (p. 127; the page follows the source's
  description as a tuple-based window on each substream followed by bag union, with ties broken by
  $\rho$; the source's formal sentence there, which keeps a tuple whose timestamp is among the $N$
  largest of its substream, agrees with it when timestamps within each substream are distinct),
  doi:10.1007/s00778-004-0147-z.
  <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/cql.pdf>
