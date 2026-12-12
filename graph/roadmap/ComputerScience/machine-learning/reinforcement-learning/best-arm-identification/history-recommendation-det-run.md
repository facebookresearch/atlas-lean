# Agreement of observed and stack recommendations

For every stack of rewards and any
number $n$ of cyclic pulls on $k\ge1$ arms, the least empirical maximizer read from the actual
arm–reward history equals the recommendation computed from each arm's consumed stack prefix.
This equality is pointwise and does not require a probabilistic assumption on the rewards.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, DOI 10.1017/9781108571401, [authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf), Algorithm 20 (p. 404), line 4, and the reward-stack construction in §4.6 (p. 65). The source does not state this pointwise identity for the chosen tie rule.
