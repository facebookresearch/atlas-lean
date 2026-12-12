# Lovász–Pelikán spectral radius extremal theorem for trees

Every tree on $n$ vertices has adjacency spectral radius between $2\cos(\pi/(n+1))$, attained only by the path, and $\sqrt{n-1}$, attained only by the star.

Let $T$ be a tree on $n\ge1$ vertices and $\lambda_1(T)$ the largest eigenvalue of its adjacency matrix. Then

$$2\cos\frac{\pi}{n+1}=\lambda_1(P_n)\le\lambda_1(T)\le\lambda_1(K_{1,n-1})=\sqrt{n-1}.$$

For $n\ge4$ equality on the left holds iff $T\cong P_n$, and on the right iff $T\cong K_{1,n-1}$; for $n\le3$ the two trees coincide and both bounds are equalities ($0$, $1$, $\sqrt2$ for $n=1,2,3$).

## Context

Graduate spectral graph theory. In Hückel theory $\lambda_1$ fixes the lowest $\pi$-orbital energy $\alpha+\lambda_1\beta$; the theorem bounds it over all acyclic conjugated skeletons.

## Depends on

None.

## Proof depends on

None.

## Expansion

Upper bound: trees are bipartite, so the spectrum is symmetric and $2\lambda_1^2\le\sum_i\lambda_i^2=\operatorname{tr}A^2=2(n-1)$. Equality forces all nonzero eigenvalues to be $\pm\lambda_1$, so $A$ has rank $2$; a bipartite graph whose adjacency matrix has rank $2$ is a complete bipartite graph plus isolated vertices, and a tree of this form is a star. Lower bound: a grafting lemma (Li–Feng) says that if a vertex carries two pendant paths of lengths $k\ge l\ge1$, replacing them by pendant paths of lengths $k+1$ and $l-1$ strictly decreases $\lambda_1$; repeated grafting turns any non-path tree into $P_n$ with strict decreases, and $\lambda_1(P_n)=2\cos(\pi/(n+1))$ from the explicit path eigenvectors $\sin(\pi jr/(n+1))$. Lean ingredients: Perron–Frobenius for nonnegative symmetric matrices, the rank-$2$ characterization, the grafting lemma via characteristic polynomial recursions, and the path spectrum.

## Sources

- L. Lovász and J. Pelikán, *On the eigenvalues of trees*, Periodica Mathematica Hungarica 3(1–2) (1973) 175–182. <https://doi.org/10.1007/bf02018473>
