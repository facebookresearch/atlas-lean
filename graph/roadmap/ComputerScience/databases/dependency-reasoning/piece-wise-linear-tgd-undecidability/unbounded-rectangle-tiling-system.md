# Unbounded rectangle tiling systems

For a positive integer $k > 0$, write $[k] = \{1, \dots, k\}$.

A *tiling system* is a tuple $\mathbb{T} = (T, L, R, H, V, a, b)$, where:

- $T$ is a finite set of *tiles*;
- $L, R \subseteq T$ are disjoint subsets of *left border tiles* and *right border tiles* ($L \cap R = \emptyset$);
- $H, V \subseteq T \times T$ are the *horizontal* and *vertical* adjacency constraints; and
- $a, b \in T$ are distinguished tiles called the *start tile* and *finish tile*, respectively.

A *tiling* for $\mathbb{T}$ is a function $f : [n] \times [m] \to T$, for some positive integers $n, m > 0$, such that:

1. $f(1, 1) = a$ and $f(1, m) = b$;
2. $f(1, i) \in L$ and $f(n, i) \in R$ for every $i \in [m]$;
3. $(f(j, i), f(j + 1, i)) \in H$ for every $j \in [n - 1]$ and $i \in [m]$ (horizontally adjacent tiles in each row, left to right); and
4. $(f(j, i), f(j, i + 1)) \in V$ for every $j \in [n]$ and $i \in [m - 1]$ (vertically adjacent tiles in each column, top to bottom).

Neither $n$ nor $m$ is fixed in advance.

The *unbounded rectangle tiling problem* $\mathsf{UnboundedTiling}$ asks, given a tiling system $\mathbb{T}$, whether there exists a tiling for $\mathbb{T}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Gerald Berger, Georg Gottlob, Andreas Pieris and Emanuel Sallinger, "The Space-Efficient Core of Vadalog", *ACM Transactions on Database Systems* 47(1), pp. 1-46, 2022, doi:[10.1145/3488720](https://doi.org/10.1145/3488720); read in the Oxford Research Archive author manuscript (<https://ora.ox.ac.uk/objects/uuid:2568901e-56c9-40f3-bb90-e4964e601411/files/sn009w3415>, 46 pp., March 2022): Section 5, p. 22 (definition of tiling systems, tilings, and $\mathsf{UnboundedTiling}$).
- Gerald Berger, Georg Gottlob, Andreas Pieris and Emanuel Sallinger, "The Space-Efficient Core of Vadalog", *Proceedings of the 38th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2019)*, pp. 270-284, 2019, doi:[10.1145/3294052.3319688](https://doi.org/10.1145/3294052.3319688); read in the Oxford Research Archive copy (<https://ora.ox.ac.uk/objects/uuid:4488ed95-c2b4-40cc-9ff2-ac97d10b0c23/files/mfcbb7ec2af4be7620b1a42ff6fdb25f8>, 12 pp.): Section 5, p. 10; and in arXiv:1809.05951v1 (<https://arxiv.org/abs/1809.05951v1>): Section 5, pp. 9-10.
