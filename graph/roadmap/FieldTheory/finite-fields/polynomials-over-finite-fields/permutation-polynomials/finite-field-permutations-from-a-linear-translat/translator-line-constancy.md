# Constancy on translator lines at parameter minus one

**Lemma (Kyureghyan, §2, proof of Theorem 2(b), p. 5).** Let $q$ be a prime power, let $n\ge 1$, and set $K=\mathbb{F}_q\subseteq E=\mathbb{F}_{q^n}$. Let $f:E\to K$, and suppose $\gamma\in E$ is nonzero and satisfies $f(z+u\gamma)=f(z)-u$ for every $z\in E$ and $u\in K$. Then the map $T:E\to E$ given by $T(z)=z+\gamma f(z)$ is constant on each translate $y+\gamma K=\{y+\gamma a:a\in K\}$, where $y\in E$.

For any $a\in K$, the translator law gives

$$T(y+\gamma a)=y+\gamma a+\gamma\bigl(f(y)-a\bigr)=y+\gamma f(y)=T(y).$$

## Depends on

- [Linear translator of a finite-field function](linear-translator.md)

## Sources

- Gohar M. Kyureghyan, [*Constructing permutations of finite fields via linear translators*](https://arxiv.org/pdf/0903.0743v2), arXiv:0903.0743v2 (8 May 2009), §2, proof of Theorem 2(b), p. 5. Published in *Journal of Combinatorial Theory, Series A* 118 (2011), 1052–1061.
