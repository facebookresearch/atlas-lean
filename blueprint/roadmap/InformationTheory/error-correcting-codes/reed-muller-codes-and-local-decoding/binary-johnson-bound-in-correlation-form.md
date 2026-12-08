# Binary Johnson bound in sign-correlation form

Read binary words of length $n \ge 1$ as $\pm 1$ vectors, with sign correlation $\langle f, g \rangle = \sum_{i=1}^{n} (-1)^{f_i}(-1)^{g_i}$, so that $\langle f, g\rangle = n - 2\Delta(f, g)$ for the Hamming distance $\Delta$. Let $w$ be a word and $c_1, \dots, c_s$ ($s \ge 1$) distinct words with $\langle c_i, c_j \rangle \le \beta n$ for all $i \ne j$ and $\langle c_i, w \rangle \ge \alpha n$ for all $i$, where $\alpha \ge 0$ and $\alpha^2 > \beta$. Then

$$s \le \frac{1 - \beta}{\alpha^2 - \beta}.$$

In particular, if an error-correcting code $E : \{0,1\}^k \to \{0,1\}^n$ has relative distance at least $1/2 - \varepsilon$, then for every word $w$ and every $\delta \ge \sqrt{\varepsilon}$ there are at most $1/(2\delta^2)$ codewords within relative distance $1/2 - \delta$ of $w$.

## Expansion

Statement prerequisites:

- [Johnson bound](../list-decoding/johnson-bound.md)
- [List-decodable code](../list-decoding/is-list-decodable.md)

Proof prerequisites:

- [Local decoding of the Hadamard code](../hadamard-code-local-decoding.md)

## Sources

- V. Guruswami, "Algorithmic Results in List Decoding", Foundations and Trends in Theoretical Computer Science 2(2), 2006, Section 3.1, Theorem 3.1 and Corollary 3.2 (case $q = 2$).
- S. Arora, B. Barak, "Computational Complexity: A Modern Approach", Cambridge University Press, 2009; web draft of January 2007, Section 17.7, Theorem 17.26 (Johnson Bound).
- V. Guruswami, A. Rudra, M. Sudan, "Essential Coding Theory", draft book, 2019.
- M. Sudan, L. Trevisan, S. Vadhan, "Pseudorandom Generators without the XOR Lemma", Journal of Computer and System Sciences, 2001.
