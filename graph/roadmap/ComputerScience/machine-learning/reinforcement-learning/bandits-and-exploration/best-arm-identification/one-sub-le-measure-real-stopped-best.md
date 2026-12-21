# Declaring the best arm from the observed history

Let $b$ be the unique best of $k\ge1$
arms with reward laws supported on $[0,1]$, and let $0\lt \delta<1$. For each other arm $i$, write
$D_i=\mu_b-\mu_i$ for its mean gap and set $c_i=\lceil128\log(8k/(\delta D_i))/D_i^2\rceil$.

Let $B=2\sum_{i\ne b}c_i$. At every fixed horizon $n\ge B$, under the canonical history law of
successive elimination with radius $\sqrt{\log(5kt^2/\delta)/t}$ once each arm in play has been
drawn $t\ge1$ times, the following joint event has probability at least $1-\delta$: the procedure
has stopped, recommends $b$, and has taken at most $B$ samples. History entries after stopping
replay the chosen arm and do not count toward this budget. With one arm $B=0$ and no sample is
required.

## Sources

- E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), §3.1, Algorithm 3, p. 1086, and Theorem 8, pp. 1086–1087. The source gives a high-probability order bound, not this numerical budget. <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>
- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020), DOI: 10.1017/9781108571401; §33.2, Definition 33.4, p. 406 in the authors’ online edition (soundness of a stopping and recommendation rule at confidence level $\delta$). The source does not state this result. <https://tor-lattimore.com/downloads/book/book.pdf>
