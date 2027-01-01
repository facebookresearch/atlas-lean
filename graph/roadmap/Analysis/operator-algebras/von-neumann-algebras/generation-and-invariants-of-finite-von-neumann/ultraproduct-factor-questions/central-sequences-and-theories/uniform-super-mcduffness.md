# Uniform super McDuffness

**Definition (Cao, Yao and Zhou, Definitions 2.1(iii) and 2.3(iii)).** Let $M$ be a type II$_1$ factor with normalized trace $\tau$, operator-norm unit ball $M_1$, and $2$-norm $\|a\|_2=\tau(a^*a)^{1/2}$. Write $[a,b]=ab-ba$. Require $M$ to be McDuff if it has separable predual. Without separable predual, require finitary McDuffness: for every finite $F\subseteq M_1$ and every $\varepsilon>0$, there are unital $2\times2$ matrix units $e_{ij}$ in $M$ with $\|[e_{ij},x]\|_2<\varepsilon$ for all $x\in F$ and all $i,j\in\{1,2\}$.

Under this McDuff hypothesis, $M$ is uniformly super McDuff if for every integer $n\geq1$ there is an integer $m\geq1$ such that every finite $F\subseteq M_1$ with $|F|\leq n$ admits a finite $G\subseteq M_1$ with $|G|\leq m$ satisfying the following condition. For any projections $p,q\in M$ with $\tau(p)=\tau(q)$ and

$$
\|[p,y]\|_2<1/m,\qquad \|[q,y]\|_2<1/m\qquad(y\in G),
$$

there is a unitary $w\in M$ with

$$
\|wpw^*-q\|_2<1/n,\qquad \|[w,x]\|_2<1/n\qquad(x\in F).
$$

The same $m$ controls the size of $G$ and the input tolerance for every such $F$; the set $G$ itself may depend on $F$. For factors without separable predual, the definition is finitary and does not assert factoriality of a central sequence algebra (Remark 2.4).

## Depends on

- [Gamma, McDuff and super McDuff properties](../central-sequence-properties.md)
- [Finite-set McDuffness](../finite-set-mcduffness.md)

## Sources

- X. Cao, Z. Yao and X. Zhou, [Super McDuff and uniformly super McDuff II$_1$ factor](https://arxiv.org/abs/2611.04842v1), Section 2, Definition 2.1(i), (iii), p. 3; Definition 2.3(i), (iii), equations (2.1) and (2.3), p. 4; Remark 2.4, pp. 4–5.
