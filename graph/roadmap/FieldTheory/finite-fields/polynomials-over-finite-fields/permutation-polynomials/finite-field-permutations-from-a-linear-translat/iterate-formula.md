# Iterates of a finite-field map defined by a linear translator

**Lemma (Kyureghyan, §2, Lemma 4, p. 6).** Let $K=\mathbb F_q\subseteq E=\mathbb F_{q^n}$, where $q$ is a prime power and $n\ge 1$. Let $f:E\to K$, $\gamma\in E\setminus\{0\}$, and $b\in K$ satisfy $f(x+u\gamma)-f(x)=ub$ for all $x\in E$ and $u\in K$. Define $T:E\to E$ by $T(x)=x+\gamma f(x)$. For every integer $k\ge 1$, the $k$-fold composition $T^k$ satisfies $T^k(x)=x+B_k\gamma f(x)$ for all $x\in E$, where the coefficient $B_k$ lies in $K$ and is given by

$$B_k=\sum_{j=0}^{k-1}(1+b)^j=\begin{cases}k,&b=0,\\ \dfrac{(1+b)^k-1}{b},&b\ne 0.\end{cases}$$

In the first case, $k$ denotes its image in $K$.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md)
- [Subfield](../../../../../Algebra/rings-and-fields/subfield.md)

## Proof depends on

- [Closed form of a first-order affine recurrence](../../../../../Algebra/algebraic-identities/first-order-affine-recurrences/eq-pow-mul-add-geom-sum.md), for the geometric sum.

## Proof

For $k=1$, the coefficient is $B_1=1$ by the definition of $T$. For $k\ge 2$, assume the formula for $T^{k-1}(x)$. Apply the translator identity with $u=B_{k-1}f(x)\in K$ to obtain $f(T^{k-1}(x))=f(x)+bB_{k-1}f(x)$. Applying $T$ once more gives the displacement coefficient $B_{k-1}+1+bB_{k-1}=1+(1+b)B_{k-1}$, which is $B_k$ by the geometric sum in equation (6).

## Sources

- Gohar M. Kyureghyan, [*Constructing permutations of finite fields via linear translators*](https://arxiv.org/pdf/0903.0743v2), arXiv:0903.0743v2 (8 May 2009), §2, equation (2) (pp. 2–3) and Lemma 4, equation (6) (p. 6). Published in *Journal of Combinatorial Theory, Series A* 118 (2011), 1052–1061.
