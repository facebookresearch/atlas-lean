# Amplification of locality-sensitive families by banding

Let $\mu$ be a probability measure on a measurable space $\Omega$ of seeds, and let $h$ be a family of hash functions $h_\omega \colon X \to Y$ indexed by the seeds $\omega \in \Omega$, for arbitrary sets $X$ and $Y$. Let $x, y \in X$ be such that the collision event $\{\omega \in \Omega : h_\omega(x) = h_\omega(y)\}$ is measurable, and let $s$ be its probability under $\mu$. For natural numbers $b$ and $r$, draw one seed $\omega_{ij}$ for each band $i \in \{1, \dots, b\}$ and row $j \in \{1, \dots, r\}$, independently, that is, under the product of $br$ copies of $\mu$ on $\Omega^{\{1, \dots, b\} \times \{1, \dots, r\}}$. The pair $x, y$ is a [candidate](band-candidate.md) when for some band $i$ every row $j$ has $h_{\omega_{ij}}(x) = h_{\omega_{ij}}(y)$. Then the pair is a candidate with probability

$$1 - (1 - s^r)^b,$$

the [banding probability](banding-prob.md) of $b$ bands of $r$ rows at $s$, for every $b$ and $r$. With $s^0 = 1$, this includes the degenerate cases: for $b = 0$ no seed makes the pair a candidate and the probability is $0$, and for $r = 0$ and $b \ge 1$ every seed does and the probability is $1$.

## Remarks

The source's claims beyond the statement above. Leskovec, Rajaraman and Ullman derive the formula for minhash signatures of two documents of Jaccard similarity $s$, divided into $b$ bands of $r$ rows (Section 3.4.2, pp. 93–94), and observe that, as a function of $s$, it is an S-curve whose threshold, the value of $s$ where it equals $1/2$, is roughly $(1/b)^{1/r}$ (p. 94). In Section 3.6.3 (pp. 105–106) they note that combining $r$ members of a $(d_1, d_2, p_1, p_2)$-sensitive family by requiring all of them to agree (the [AND-construction](and-hash.md)) gives a $(d_1, d_2, p_1^r, p_2^r)$-sensitive family, and that combining $b$ members by requiring at least one of them to agree (the OR-construction) gives a $(d_1, d_2, 1 - (1 - p_1)^b, 1 - (1 - p_2)^b)$-sensitive family. An $r$-way AND followed by a $b$-way OR mirrors $b$ bands of $r$ rows, and turns a collision probability $p$ into $1 - (1 - p^r)^b$; for $r = b = 4$ they tabulate this map and use it to amplify a $(0.2, 0.6, 0.8, 0.4)$-sensitive family into a $(0.2, 0.6, 0.8785, 0.0985)$-sensitive one (Example 3.19 and Figure 3.11, pp. 106–107).

## Sources

- J. Leskovec, A. Rajaraman and J. D. Ullman, *Mining of Massive Datasets*, 3rd ed., Cambridge University Press, 2020, Chapter 3 (Finding Similar Items), Section 3.4.2, items 1 to 4, pp. 93–94 (the candidate probability $1 - (1 - s^r)^b$), and Section 3.6.3 with Example 3.19, pp. 105–107; read in the third-edition chapter posted by the authors at <http://infolab.stanford.edu/~ullman/mmds/ch3n.pdf>, through its Internet Archive copy. The statement for an arbitrary family with independently drawn seeds and a measurable collision event is derived here from the computation of Section 3.4.2.
