# Iterates of the translator map

Let $q$ be a prime power and $n\ge1$ an integer. Let $K=\mathbb F_q$ and $E=\mathbb F_{q^n}$, with $K$ a subfield of $E$. Let $f:E\to K$, let $b\in K$, and let $\gamma\in E\setminus\{0\}$ be a $b$-linear translator of $f$. Define $F:E\to E$ by $F(x)=x+\gamma f(x)$.

For each integer $k\ge1$, let $F^k$ denote the $k$-fold composition of $F$ with itself, and define $B_k\in K$ by

$$
B_k=\sum_{j=0}^{k-1}(1+b)^j
=
\begin{cases}
k\cdot1_K,&b=0,\\
\displaystyle\frac{(1+b)^k-1}{b},&b\ne0.
\end{cases}
$$

Here $1_K$ is the multiplicative identity of $K$, and $k\cdot1_K$ means its sum with itself $k$ times. For every $x\in E$ and every integer $k\ge1$,

$$
F^k(x)=x+B_k\gamma f(x).
$$

## Depends on

- [The Galois field with pⁿ elements](../../finite-field-existence.md)
- [Subfield](../../../../Algebra/rings-and-fields/subfield.md)
- [Linear translator](linear-translator.md)

## Proof depends on

- [Linear translator](linear-translator.md)
- [Closed form of a first-order affine recurrence](../../../../Algebra/algebraic-identities/first-order-affine-recurrences/eq-pow-mul-add-geom-sum.md)
- The induction in Kyureghyan, §2, proof of Lemma 4 (p. 6).

## Sources

- Gohar M. Kyureghyan, *Constructing permutations of finite fields via linear translators*, *Journal of Combinatorial Theory, Series A* 118 (2011), 1052–1061. [Author's version, arXiv:0903.0743v2](https://arxiv.org/pdf/0903.0743v2), §2, Lemma 4, equation (6), p. 6.
