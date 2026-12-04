# Differential privacy gives collusion resistance

If a mechanism $M$ gives $\varepsilon$-differential privacy, then for every non-negative function $g$ on its range and all inputs $d_1, d_2$ differing in at most $t$ coordinates,

$$
\mathbb E[g(M(d_1))] \le e^{\varepsilon t}\, \mathbb E[g(M(d_2))].
$$

Taking $g$ to be the total utility of a coalition of $t$ players bounds what the coalition can gain by joint misreports.

## Proof sketch

Change the $t$ coordinates one at a time and apply [approximate truthfulness](differential-privacy-gives-approximate-truthfulness.md) $t$ times.

## Depends on

- [The exponential mechanism over a measure space](the-exponential-mechanism-over-a-measure-space.md)

## Proof depends on

- [Differential privacy gives approximate truthfulness](differential-privacy-gives-approximate-truthfulness.md)

## Sources

- Frank McSherry and Kunal Talwar, "Mechanism Design via Differential Privacy", 48th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2007), 94–103, doi:10.1109/FOCS.2007.66, Section 2.2, Corollary 4 (p. 97).
