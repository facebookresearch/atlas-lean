# Shuffling by sorting random tags

Let $n$ be a positive integer. To shuffle $n$ words by random tags, attach a random key to each word and perform an oblivious sort with a fixed access pattern, comparing the keys and moving each word with its key.

For the finite tag convention used here, take an integer $L \ge n$ and sample a function $\tau : \{1,\ldots,n\} \to \{1,\ldots,L\}$ uniformly. Word $i$ receives key $\tau(i)$. A collision means that two different words receive the same key. This definition describes one draw, without prescribing a recovery rule for collisions. For a draw without collisions, the destination permutation is the ranking permutation of the tags, with both words and positions numbered from $1$. Thus the destination of word $i$ is

$$
\pi(i) = 1 + \#\{j \in \{1,\ldots,n\} : \tau(j) < \tau(i)\}.
$$

For $n=1$ the sole destination is $1$. The permutation maps an input position to an output position, not the other way round.

## Depends on

- [Oblivious sorting with a fixed access pattern](fixed-pattern-oblivious-sort.md)
- [The collision experiment](../../cryptography/hash-functions/birthday-bound/collision-game.md)
- [The ranking permutation](../../sorting-and-searching/sorting-networks/sorting-networks-and-the-zero-one-principle/rank-perm.md)

## Proof depends on

None.

## Sources

- [G. Asharov, T.-H. H. Chan, K. Nayak, R. Pass, L. Ren and E. Shi, *Bucket Oblivious Sort: An Extremely Simple Oblivious Sort*, SOSA 2020](https://elaineshi.com/docs/bucket-osort.pdf), §1.1, PDF p. 1 (random keys followed by oblivious sorting), and §4.1, PDF p. 5 (uniform labels and collisions; that implementation retries on a collision).
- [Z. Chang, D. Xie and F. Li, *Oblivious RAM: A Dissection and Experimental Evaluation*, Proceedings of the VLDB Endowment 9(12), 2016](https://users.cs.utah.edu/~lifeifei/papers/oramvldb16.pdf), §§3–4.1, PDF p. 3 (sorting tagged blocks and the direction of the permutation in Algorithm 1, line 5).
- O. Goldreich and R. Ostrovsky, *Software Protection and Simulation on Oblivious RAMs*, Journal of the ACM 43(3), 1996, pp. 431–473, read in the [authors' copy](https://web.cs.ucla.edu/~rafail/PUBLIC/09JACM.pdf), §4.2, p. 22 as printed on that copy (random function and rank convention; the tag set there has size $n^2/\varepsilon$).
