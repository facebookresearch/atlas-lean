# Empirical recommendation from an observed history

Given a history of $n$ arm–reward
pairs for $k\ge1$ arms, score each arm by its total observed reward divided by its pull count;
an unobserved arm has score zero. Recommend the least-index arm with maximal score.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, DOI 10.1017/9781108571401, [authors' online edition](https://tor-lattimore.com/downloads/book/book.pdf), Algorithm 20 (p. 404), line 4. The source does not prescribe the tie rule.
