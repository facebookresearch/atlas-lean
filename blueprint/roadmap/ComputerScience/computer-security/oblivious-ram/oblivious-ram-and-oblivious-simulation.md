# Oblivious RAM and oblivious simulation

An oblivious RAM is a randomized machine whose sequence of memory addresses, as a probability distribution, reveals nothing about its input beyond its running time; an oblivious simulation runs an arbitrary program on such a machine.

A RAM is modelled as a CPU interacting with a memory by messages $(i, a, v)$ of an instruction, an address and a value. The **access pattern** $A(y)$ of a deterministic RAM on input $y$ is the sequence $(a_1, a_2, \dots)$ of addresses in the messages its CPU sends. A *probabilistic RAM* has a CPU with oracle access to a function $f$; its access pattern $\tilde A(y)$ is the random variable equal to the access pattern on input $y$ with oracle $f$, for $f$ chosen uniformly at random.

- A probabilistic RAM is an **oblivious RAM** if, for every two inputs $y_1$ and $y_2$ such that $|\tilde A(y_1)|$ and $|\tilde A(y_2)|$ are identically distributed, $\tilde A(y_1)$ and $\tilde A(y_2)$ are identically distributed.
- A probabilistic RAM $R'$ **obliviously simulates** a RAM $R$ if (1) for every input $y$ and every oracle $f$, the output of $R'$ on $y$ with oracle $f$ equals the output of $R$ on $y$; (2) $R'$ is oblivious; and (3) the distribution of the running time of $R'$ on $y$ is determined by the running time of $R$ on $y$.

So in an oblivious simulation the distribution of the access pattern depends only on the running time of the simulated program. The **overhead** of a simulation is the ratio of the number of steps of $R'$ to the number of steps of $R$ it simulates.

Example: reading and rewriting every one of the $m$ memory cells, in a fixed order, at each virtual access gives a deterministic oblivious simulation with overhead $m$; deterministic simulations cannot do better, which is why obliviousness is defined over the machine's random choices.

A computational variant is used for outsourced storage. For data request sequences $\vec y$ of read and write operations, let $A(\vec y)$ be the sequence of storage accesses; the construction is secure if for any two request sequences $\vec y$ and $\vec z$ of the same length, $A(\vec y)$ and $A(\vec z)$ are computationally indistinguishable to anyone but the client, and it returns data consistent with $\vec y$ except with probability negligible in $|\vec y|$. Neither definition hides when or how often requests are made.

## Depends on

None.

## Proof depends on

None.

## Sources

- [O. Goldreich and R. Ostrovsky, "Software protection and simulation on oblivious RAMs", *Journal of the ACM* 43(3):431–473, 1996](https://doi.org/10.1145/233551.233553): Section 1.2 (oblivious machines; the trivial scanning simulation and its factor-$m$ overhead, optimal among deterministic schemes) and Section 2.3, Definitions 16–19 (access pattern, access pattern of a probabilistic RAM, oblivious RAM, oblivious simulation)
- [E. Stefanov, M. van Dijk, E. Shi, T.-H. H. Chan, C. Fletcher, L. Ren, X. Yu and S. Devadas, "Path ORAM: an extremely simple oblivious RAM protocol", full version, arXiv:1202.5150v3, 2014](https://arxiv.org/abs/1202.5150v3): Section 2, Definition 1 (computational security definition for request sequences of equal length; correctness up to negligible failure; timing channel excluded); journal version below
- [E. Stefanov, M. van Dijk, E. Shi, T.-H. H. Chan, C. Fletcher, L. Ren, X. Yu and S. Devadas, "Path ORAM: an extremely simple oblivious RAM protocol", *Journal of the ACM* 65(4):1–26, 2018](https://doi.org/10.1145/3177872): journal version of the same paper
