# Counting parking functions with a given descent set by their content

The descent set
of a word $w = (w_1, \dots, w_n)$ is $\{i : 1 \le i \le n - 1,\ w_i > w_{i+1}\}$. Let $n \in \mathbb{N}$ and let $I$ be any finite set of natural numbers (when $I \not\subseteq \{1, \dots, n - 1\}$, both sides are $0$). Then the number of parking functions of
length $n$ with descent set $I$ equals the sum, over the nondecreasing parking functions $\beta$
of length $n$, of the number of words of length $n$ with descent set $I$ whose multiset of
letters is the multiset of entries of $\beta$.

## Sources

- Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton, Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Lemma 17.

The source assumes $I \subseteq \{1, \dots, n - 1\}$; the general case for any finite $I \subset \mathbb{N}$ is derived here.
