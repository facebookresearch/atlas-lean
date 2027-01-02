# Pollard's strong consistency of k-means clustering

If the population k-means problem has a unique optimal set of centers and using $k$ centers beats $k-1$, the empirical k-means centers converge almost surely to the population optimum.

**Theorem (Pollard).** Let $P$ be a Borel probability measure on $\mathbb R^d$ with $\int\|x\|^2\,dP<\infty$, and for a nonempty finite set $A\subset\mathbb R^d$ with at most $k$ points let

$$
W(A,P)=\int\min_{a\in A}\|x-a\|^2\,P(dx),\qquad m_k(P)=\inf_{1\le|A|\le k}W(A,P).
$$

Suppose $m_j(P)>m_k(P)$ for all $1\le j<k$ and that the minimizer $\bar A(k)$ of $W(\cdot,P)$ over sets of at most $k$ points is unique. Let $P_n$ be the empirical measure of $n$ i.i.d. draws from $P$ and $A_n$ any minimizer of $W(\cdot,P_n)$ over sets of at most $k$ points. Then, almost surely, $A_n\to\bar A(k)$ in the Hausdorff metric and $m_k(P_n)\to m_k(P)$. The same conclusion holds with $\|x-a\|^2$ replaced by $\phi(\|x-a\|)$ for a continuous nondecreasing $\phi$ with $\phi(0)=0$ and $\phi(2r)\le\lambda\phi(r)$, provided $\int\phi(\|x\|)\,dP<\infty$ and the strict inequalities and the uniqueness above hold for this loss.

## Expansion

Define the within-cluster cost $W(A,P)$ for finite center sets and the optimal cost $m_k$. Show by induction on $k$ that, almost surely, eventually all empirical optimal centers lie in a fixed compact ball; the strict inequality $m_{k-1}>m_k$ prevents a center escaping to infinity. On that ball apply a uniform strong law of large numbers over the class $\{x\mapsto\min_{a\in A}\|x-a\|^2\}$, then use continuity of $W(\cdot,P)$ and uniqueness of the minimizer.

## Depends on

- [The k-means cost](../k-means-clustering/cost.md)

## Proof depends on

- [The k-means cost](../k-means-clustering/cost.md)

## Sources

- D. Pollard, *Strong consistency of k-means clustering*, Annals of Statistics 9(1) (1981), main theorem (Section 2) and its proof. <https://doi.org/10.1214/aos/1176345339>
