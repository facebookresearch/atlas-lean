# Scalar constraint for a collision of a translator map

**Lemma (Kyureghyan, §2, proof of Theorem 2(a), equation (4) and the calculation following it, p. 4).** Let $q$ be a prime power, let $n\ge 1$, and set $K=\mathbb{F}_q\subseteq E=\mathbb{F}_{q^n}$. Let $f:E\to K$, and suppose $\gamma\in E$ is nonzero and satisfies $f(z+u\gamma)=f(z)+ub$ for every $z\in E$ and $u\in K$, where $b\in K$. Define $T:E\to E$ by $T(z)=z+\gamma f(z)$. If $x,y\in E$ satisfy $T(x)=T(y)$, then $a=f(y)-f(x)\in K$ satisfies

$$x=y+\gamma a,\qquad a=-ab.$$

Rearranging $T(x)=T(y)$ gives the first identity. Applying the translator law at $y$ with scalar $a$ gives $f(x)-f(y)=ab$, which is the second identity by the definition of $a$.

## Depends on

- [Linear translator of a finite-field function](linear-translator.md)

## Sources

- Gohar M. Kyureghyan, [*Constructing permutations of finite fields via linear translators*](https://arxiv.org/pdf/0903.0743v2), arXiv:0903.0743v2 (8 May 2009), §2, proof of Theorem 2(a), equation (4) and the calculation following it, p. 4. Published in *Journal of Combinatorial Theory, Series A* 118 (2011), 1052–1061.
